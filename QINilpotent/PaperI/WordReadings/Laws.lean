module

public import QINilpotent.PaperI.WordReadings.Product

/-! The horizontal lift satisfies both hypotheses of the comparison argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {O : Origins μ G} {f : Ω → G → V}
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (q : L →ₗ[ℝ] Z)
    {t : Triple V Z} (hq : ∀ a b d, q (H.tensor.T a b d) = t.T a b d)

variable [IsProbabilityMeasure μ] (F : FirstPaths K O f)
include F

include hq in
theorem FirstPaths.cubic :
    CubicPath t (cuts H O) (firstPath H f) (reading H (actionReader H q) f)
      (reading H (q.comp (H.layer 2)) f) := by
  refine ⟨F.short_reading H _,F.short_reading H _,fun w => ?_,fun w => ?_⟩
  · filter_upwards [F.read_defect H (actionReader H q) w] with ω h
    intro v
    rw [h.1,action_product H q hq,h.2.1,h.2.2]
  · filter_upwards [F.read_defect H (q.comp (H.layer 2)) w] with ω h
    rw [h.1,cubic_product H q hq,h.2.1,h.2.2]
    rfl

theorem FirstPaths.pair {A : Type*} [AddCommGroup A] [Module ℝ A]
    {j : V →ₗ[ℝ] A} {γ : A →ₗ[ℝ] A →ₗ[ℝ] Z}
    (b : ∀ a d, q (e.ad (i a) (i d)) = γ (j a) (j d)) :
    PairPath γ (cuts H O) (fun w ω => j (firstPath H f w ω)) (reading H (q.comp (H.layer 1)) f) := by
  refine ⟨F.short_reading H _,fun w => ?_⟩
  filter_upwards [F.read_defect H (q.comp (H.layer 1)) w] with ω h
  rw [h.1]
  simp only [LinearMap.comp_apply,H.layer_product_one,map_add,map_smul,add_sub_cancel_left,
    ← H.incl_first,b,h.2.1,h.2.2]
  rfl

end QINilpotent.PaperI.Geometry
