module

public import QINilpotent.PaperI.BoxModel.Half

/-! The quotient class of a projected free point is unchanged when the letters of greater weight are stretched. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open MeasureTheory.Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable [IsIsometricSMul G G] {ι : Type*} [Fintype ι] (f : Flag.Frame H.tensor ι)
    {A : V ≃ₗ[ℝ] V} {K J : ℝ≥0} {B : G ≃ G} {o : G}
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (S : Stratified d D' j m)
    {π : N →* G} (h : Flow.Graded e i d j π LinearMap.id)
attribute [local instance] Horizontal.normal_I

include h in
omit [Fintype ι] in
theorem stretch_class (T : N →* N) (t : ℝ)
    (act : ∀ v, T (S.horizontal.lift v) = S.horizontal.lift (stretch f 1 t v)) (w : N) :
    (π (T w) : G ⧸ H.horizontal.I (Cones.aboveHalf f)) = π w := by
  have he (v : V) : π (S.horizontal.lift v) = H.horizontal.lift v := h.lift _
  obtain ⟨z,rfl⟩ := words_onto S w
  induction z with
  | nil => simp [wordPoint]
  | cons v z ih =>
    rw [wordPoint,map_mul,act,map_mul,map_mul,he,he,QuotientGroup.mk_mul,
      QuotientGroup.mk_mul,ih,stretch_coset H f]

omit [Fintype ι] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem lifted_top {x : V} (hx : x ∈ f.layer 1) :
    H.horizontal.lift x ∈ H.horizontal.I (Cones.aboveHalf f) := by
  apply H.horizontal.mem_I
  rw [Cones.aboveHalf_eq]
  exact (le_iSup₂ (f := fun s (_ : 1/2 < s) => f.layer s) 1 (by norm_num)) hx

end QINilpotent.PaperI.Geometry
