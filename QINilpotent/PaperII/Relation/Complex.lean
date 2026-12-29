module

public import QINilpotent.PaperII.Relation.Insertion

/-! Paper II §5, red:relation. An arbitrary complex covector
is given by its real and imaginary parts. The conclusion tests
the complex derivative on real compactly supported smooth functions,
which suffice by linearity. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem test_integrable (H : Stratified e D i c) (C : Form V 2 →L[ℝ] ℂ)
    (ma : AEStronglyMeasurable a μ) (bd : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖a x‖ ≤ R)
    (χ : Kernel e) (ξ : V →L[ℝ] ℝ) :
    Integrable (fun x => a x * C (area (diff i e χ.val x) ξ)) μ := by
  obtain ⟨R,h⟩ := bd
  refine Integrable.bdd_mul ?_ ma h
  have t : Continuous (diff i e χ.val) :=
    ((test_smooth χ).gradient H.smooth).continuous.clm_comp continuous_const
  apply (C.continuous.comp (area_cont.comp (t.prodMk (continuous_const (y := ξ))))).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact (test_compact χ) ?_
  intro x hx
  by_contra n
  have v := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (gradient e χ.val) from
    fun t => n (gradient_support e χ.val t))
  apply hx
  change C (area (diff i e χ.val x) ξ) = 0
  rw [diff,v,ContinuousLinearMap.zero_comp,area,wedge_zero,map_zero]

def weakDerivativeZero (μ : Measure G) (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (a : G → ℂ) (v w : V) :=
  ∀ χ : Kernel e, (∫ x, a x * ((Complex.ofReal (field e (i v) χ.val x)) +
    (Complex.ofReal (field e (i w) χ.val x)) * Complex.I) ∂μ) = 0

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem insert_eval (C : Form V 2 →L[ℝ] ℂ) (ξ η ζ : V →L[ℝ] ℝ) :
    (ζ (realPart C ξ - imagPart C η) : ℂ) + (ζ (imagPart C ξ + realPart C η) : ℂ) * Complex.I =
      -(C (area ζ ξ) + Complex.I * C (area ζ η)) := by
  rw [map_sub,map_add,← real_eval,← imag_eval,← imag_eval,← real_eval,
    area_skew ζ ξ,area_skew ζ η,map_neg,map_neg]
  apply Complex.ext <;> simp <;> ring

theorem red_relation (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (h : IsRelation e i C)
    (eig : ∀ᵐ x ∂μ, ∀ A, blockAt H.horizontal B x A → Eigen C J K A (a x))
    (ma : AEStronglyMeasurable a μ) (bd : ∃ R : ℝ, ∀ᵐ x ∂μ, ‖a x‖ ≤ R)
    (ξ η : V →L[ℝ] ℝ) :
    weakDerivativeZero μ e i a (realPart C ξ - imagPart C η) (imagPart C ξ + realPart C η) := by
  intro χ
  let f (ξ : V →L[ℝ] ℝ) (x : G) := a x * C (area (diff i e χ.val x) ξ)
  have z (ξ) : (∫ x, f ξ x ∂μ) = 0 :=
    limit_integral H hf hi h eig bd (test_smooth χ) (test_compact χ) ξ
  have t (ξ) : Integrable (f ξ) μ := test_integrable H C ma bd χ ξ
  refine Eq.trans (integral_congr_ae (g := fun x => -(f ξ x + Complex.I * f η x)) ?_) ?_
  · filter_upwards with x
    change a x * (((diff i e χ.val x) (realPart C ξ - imagPart C η) : ℂ) +
      ((diff i e χ.val x) (imagPart C ξ + realPart C η) : ℂ) * Complex.I) = _
    rw [insert_eval]
    unfold f
    ring
  rw [integral_neg,integral_add (t ξ) ((t η).const_mul _),integral_const_mul,
    z,z,mul_zero,add_zero,neg_zero]

end QINilpotent.PaperII.Relation
