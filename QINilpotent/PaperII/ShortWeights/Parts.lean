module

public import QINilpotent.PaperII.ShortWeights.Relative

/-! The global cofactor identity against a local test. Restricting to a window allows the full divergence calculation to be reused. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Complex Weak Stratified Fibres Admissible
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {u z : ℂ} {n k : ℕ} {m r : G → ℂ}
variable {s : Set G} {x : G} {v : V} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {b : G → A}

namespace AreaMap
variable (h : AreaMap H μ F s)
include h

theorem parts_real (w : Law H μ F s) (φ : Kernel e)
    {g : G → ℝ} (a : LocallyLipschitz g) (v : V) :
    (∫ x in s, φ.val (F x) * diff e i g x (H.cofactorField F v x) ∂μ) =
      -(∫ x in s, field e (i v) φ.val (F x) * (g x * signed e D F x) ∂μ) := by
  obtain ⟨W,t,p⟩ := window e (F := F)
    (isProperMap_iff_isCompact_preimage.mpr ⟨h.lip.continuous,fun _ =>
      h.growth.compact D h.lip.continuous⟩) (test_compact φ).isCompact
  let ψ : Test e W := ⟨φ.val,test_smooth φ,test_compact φ,p⟩
  have q := t.parts w ψ a v
  rw [inter_comm,← Measure.restrict_restrict t.source.measurableSet] at q
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := F ⁻¹' W) (fun x hx => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := F ⁻¹' W) (fun x hx => ?_)] at q
  · exact q
  · have u : field e (i v) ψ.val (F x) = 0 := by
      by_contra n
      exact hx (p (field_support H.smooth (test_smooth ψ) _ (subset_tsupport _ n)))
    rw [u,zero_mul]
  have u : ψ.val (F x) = 0 := by
    by_contra n
    exact hx (p (subset_tsupport _ n))
  rw [u,zero_mul]

omit [IsIsometricSMul G G] [FiniteDimensional ℝ L] [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem test_integrable (φ : Kernel e) (l : LocallyIntegrable m (μ.restrict s)) :
    Integrable (fun x => φ.val (F x) • m x) (μ.restrict s) := by
  have cp := h.growth.compact D h.lip.continuous (test_compact φ).isCompact
  have r : HasCompactSupport (φ.val ∘ F) :=
    cp.of_isClosed_subset (isClosed_tsupport _) (tsupport_comp_subset_preimage _ h.lip.continuous)
  exact l.integrable_smul_left_of_hasCompactSupport ((test_cont φ).comp h.lip.continuous) r

theorem parts (w : Law H μ F s) (φ : Kernel e) (a : LocallyLipschitz m) (v : V) :
    (∫ x in s, φ.val (F x) • signed e D F x • relativeD H F m x v ∂μ) =
      -(∫ y, field e (i v) φ.val y • fibreSum e D F s m y ∂μ) := by
  have f := (signed_local H μ h.lip).smul_continuous a.continuous
  let ψ : Kernel e := ⟨field e (i v) φ.val,(test_smooth φ).field (stratifiedLaw H) _,
    (test_compact φ).of_isClosed_subset (isClosed_tsupport _) (field_support H.smooth
      (test_smooth φ) _),subset_univ _⟩
  have j := f.mono_measure (Measure.restrict_le_self (s := s))
  rw [h.push a.continuous.aestronglyMeasurable j (test_compact ψ) (test_cont ψ)]
  have t := h.test_integrable φ (h.relative_local a v)
  have k := h.test_integrable ψ j
  have eq (C : ℂ →L[ℝ] ℝ) :
      C (∫ x in s, φ.val (F x) • signed e D F x • relativeD H F m x v ∂μ) =
      C (-(∫ x in s, field e (i v) φ.val (F x) • signed e D F x • m x ∂μ)) := by
    rw [map_neg,← C.integral_comp_comm t]
    rw [← C.integral_comp_comm k]
    have b := h.parts_real w φ (C.lipschitzWith.locallyLipschitz.comp a) v
    refine Eq.trans ?_ (b.trans ?_)
    · apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae h.regular,ae_restrict_mem h.measurable,
        ae_restrict_of_ae (Admissible.chain H μ a C.differentiable)] with x q p d
      rw [signed_relative H m v (q p),map_smul,smul_eq_mul,d,C.fderiv,LinearMap.comp_apply]
      rfl
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_smul,smul_eq_mul,Function.comp_apply,mul_comm (signed e D F _)]
    rfl
  exact Complex.ext (eq reCLM) (eq imCLM)

end AreaMap

end QINilpotent.PaperII.Short
