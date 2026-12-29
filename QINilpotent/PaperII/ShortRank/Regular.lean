module

public import QINilpotent.PaperII.ShortRank.Kernel

/-! Discard the singular points when their horizontal cofactors vanish. This preserves the admissibility law and the signed degree. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Weak Admissible Fibres Stratified
variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {s W U : Set G} {a : ℝ}

structure Sheet (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G) : Prop where
  law : Law H μ F s
  regular : ∀ᵐ x ∂μ, x ∈ s ↔ signed e D F x ≠ 0
  nz : Contributes μ e D F s

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem thin_of_regular (l : LocallyLipschitz F) {x : G} (h : signed e D F x ≠ 0) :
    ThinKernel e i (H.pansuBlock F x) := by
  refine ⟨0,fun y hy => ?_⟩
  have z : y = 0 := (H.block_bijective l h).1 (hy.trans (map_zero _).symm)
  simp [z]

theorem sheet (l : LocallyLipschitz F) (n : a ≠ 0) (deg : Degree.hasDegree μ e D F a)
    (rank : ∀ᵐ x ∂μ, ThinKernel e i (H.pansuBlock F x) → signed e D F x ≠ 0) :
    ∃ s, Sheet H μ F s := by
  have m := (signed_local H μ l).aestronglyMeasurable
  let s := {x | m.mk (signed e D F) x ≠ 0}
  have ms : MeasurableSet s := (measurableSet_eq_fun m.measurable_mk measurable_const).compl
  have r : ∀ᵐ x ∂μ, x ∈ s ↔ signed e D F x ≠ 0 := by
    filter_upwards [m.ae_eq_mk] with x hx
    exact iff_of_eq (congrArg (· ≠ 0) hx.symm)
  have w : Law H μ F s := by
    refine ⟨l,ms,fun v φ => Eq.trans (integral_congr_ae ?_) (H.cofactor_divergence μ l v φ)⟩
    filter_upwards [H.ae_pansu μ l,rank,r] with x hx k u
    by_cases b : x ∈ s
    · rw [indicator_of_mem b]
    have z : H.cofactorField F v x = 0 := by
      by_contra ht
      exact b (u.mpr (k (thin_of_cofactor l hx ht)))
    rw [indicator_of_notMem b,z]
  refine ⟨s,w,r,(degree_density deg ?_ ms).contributes n⟩
  filter_upwards [r] with x hx h
  exact of_not_not fun h' => h (hx.mpr h')

end QINilpotent.PaperII.Short
