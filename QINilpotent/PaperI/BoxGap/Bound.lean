module

public import QINilpotent.PaperI.BoxGap.Ratio

/-! A uniform constant for expanding and estimating by the weights of the frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]
variable {d t : ℝ} {A : V →ₗ[ℝ] V}
variable [FiniteDimensional ℝ V]

noncomputable def pieceBound := ∑ s ∈ levels f, ‖(piece f s).toContinuousLinearMap‖

theorem pieceBound_nonneg : 0 ≤ pieceBound f := Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [Fintype ι] in
theorem piece_est (s : ℚ) (x : V) :
    ‖piece f s x‖ ≤ ‖(piece f s).toContinuousLinearMap‖ * ‖x‖ :=
  (piece f s).toContinuousLinearMap.le_opNorm x

theorem norm_by_pieces (x : V) {b : ℝ} (h : ∀ s ∈ levels f,
    ‖piece f s x‖ ≤ ‖(piece f s).toContinuousLinearMap‖ * b) :
    ‖x‖ ≤ pieceBound f * b := by
  conv => lhs; rw [← sum_piece f x]
  rw [pieceBound,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

theorem by_pieces {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : V →ₗ[ℝ] E) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s ∈ levels f, ∀ x ∈ f.layer s, ‖T x‖ ≤ b * ‖x‖) (x : V) :
    ‖T x‖ ≤ pieceBound f * b * ‖x‖ := by
  conv => lhs; rw [← sum_piece f x,map_sum]
  rw [pieceBound,Finset.sum_mul,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  refine (h s hs _ (piece_mem f s x)).trans
    ((mul_le_mul_of_nonneg_left (piece_est f s x) hb).trans_eq ?_)
  ring

end QINilpotent.PaperI.Geometry
