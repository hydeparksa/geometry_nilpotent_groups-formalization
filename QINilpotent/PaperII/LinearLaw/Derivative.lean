module

public import QINilpotent.PaperII.GraphLimit.Rank

/-! The weak horizontal derivative of a component of the displacement
is represented by the corresponding component of the block minus the
identity. -/
@[expose] public section
namespace QINilpotent.PaperII.LinearLaw
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open FiniteType Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {k l : ℝ≥0} {v : V} {ξ : V →ₗ[ℝ] ℝ}
    {N : Submodule ℝ (V →ₗ[ℝ] V)}
    {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}

noncomputable def component (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (p : LocallyLipschitz F) (ξ : V →ₗ[ℝ] ℝ) :=
  regular μ e univ (coordinates (H.offset_local p).continuous ξ)

noncomputable def tested (H : Stratified e D i c) (F : G → G) (ξ : V →ₗ[ℝ] ℝ)
    (v : V) (φ : Test e univ) (x : G) :=
  φ.val x * ξ (Energy.gradient H F x v)

theorem scalar (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (p : LocallyLipschitz F) (ξ : V →ₗ[ℝ] ℝ) (v : V) (φ : Test e univ) :
    Integrable (tested H F ξ v φ) μ ∧
      horizontal (stratifiedLaw H) univ i v (component H μ p ξ) φ =
        ((∫ x, tested H F ξ v φ x ∂μ : ℝ) : ℂ) := by
  let ψ : Weak.Kernel e := ⟨φ.val,test_smooth φ,test_compact φ,subset_univ _⟩
  let d := testField (stratifiedLaw H) univ (i v) φ
  have t := ((test_cont d).smul (H.offset_local p).continuous).integrable_of_hasCompactSupport
    ((test_compact d).smul_right (f' := H.offset F)) (μ := μ)
  obtain ⟨b,r⟩ := Variation.weak_offset H μ p v ψ
  let X := ξ.toContinuousLinearMap
  have a (x) : X (φ.val x • Energy.gradient H F x v) = tested H F ξ v φ x := map_smul X _ _
  have f (x) : X (d.val x • H.offset F x) =
      d.val x * coordinates (H.offset_local p).continuous ξ x := map_smul X _ _
  constructor
  · exact (X.integrable_comp b).congr (Eventually.of_forall a)
  have w : (∫ x, tested H F ξ v φ x ∂μ) =
      -(∫ x, d.val x * coordinates (H.offset_local p).continuous ξ x ∂μ) := by
    refine (integral_congr_ae (Eventually.of_forall fun x => (a x).symm)).trans ?_
    rw [X.integral_comp_comm b,r,map_neg]
    exact congrArg Neg.neg ((X.integral_comp_comm t).symm.trans
      (integral_congr_ae (Eventually.of_forall f)))
  rw [w,Complex.ofReal_neg]
  rfl

end QINilpotent.PaperII.LinearLaw
