module

public import QINilpotent.PaperII.Variation.Duality

/-! The distribution of a continuous displacement. Differentiating
a test in each direction and pairing with this distribution gives
exactly the integrated rank-one matrix used in the linear term. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {Ω : Set G} [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {F : G → G} {k : G → L}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem test_smul_int (ζ : Test e Ω) (hk : Continuous k) :
    Integrable (fun x => ζ.val x • k x) μ :=
  ((test_cont ζ).smul hk).integrable_of_hasCompactSupport (test_compact ζ).smul_right

noncomputable def distribution (e : ExpChart G L) (Ω : Set G) {k : G → L} (hk : Continuous k) :
    Test e Ω →ₗ[ℝ] L where
  toFun ζ := ∫ x, ζ.val x • k x ∂μ
  map_add' := by
    intro ζ η
    simp only [Submodule.coe_add,Pi.add_apply,add_smul,
      integral_add (test_smul_int μ ζ hk) (test_smul_int μ η hk)]
  map_smul' := by
    intro a ζ
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_assoc,integral_smul,RingHom.id_apply]

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem distribution_apply (hk : Continuous k) (ζ : Test e Ω) :
    distribution μ e Ω hk ζ = ∫ x, ζ.val x • k x ∂μ := rfl

omit [FiniteDimensional ℝ L] in
include H in
theorem matrix_int (hk : Continuous k) (ζ : Test e Ω) :
    Integrable (fun x => (gradient e ζ.val x).smulRight (k x)) μ := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact isBoundedBilinearMap_smulRight.continuous.comp
        (((test_smooth ζ).gradient H.smooth).continuous.prodMk hk)
    · apply HasCompactSupport.of_support_subset_isCompact (test_compact ζ)
      exact Function.support_subset_iff'.mpr fun x hx =>
        flux_off (e := e) ⟨ζ.val,test_smooth ζ,test_compact ζ,subset_univ _⟩ x hx _

theorem distribution_matrix (hk : Continuous k) (ζ : Test e Ω) :
    ((distribution μ e Ω hk).comp ((testField H.smooth Ω).flip ζ)).toContinuousLinearMap =
      ∫ x, (gradient e ζ.val x).smulRight (k x) ∂μ := by
  have int := matrix_int H μ hk ζ
  ext v
  rw [ContinuousLinearMap.integral_apply int]
  rfl

theorem linear_term (hk : Continuous k) (ζ : Kernel e) (hζ : tsupport ζ.val ⊆ Ω)
    (P : (L →L[ℝ] L) → ℝ) :
    linearTerm μ ζ P k =
      fderiv ℝ P (ContinuousLinearMap.id ℝ L) ((distribution μ e Ω hk).comp
        ((testField H.smooth Ω).flip ⟨ζ.val,test_smooth ζ,test_compact ζ,hζ⟩)).toContinuousLinearMap := by
  rw [distribution_matrix H μ hk]
  have int := matrix_int H μ hk ζ
  exact (fderiv ℝ P (ContinuousLinearMap.id ℝ L)).integral_comp_comm int

end QINilpotent.PaperII.Variation
