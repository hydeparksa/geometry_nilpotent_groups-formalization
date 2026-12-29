module

public import QINilpotent.PaperI.BoxGap.Bound

/-! The off-diagonal part of an upper flag map costs at most the inverse gap power. -/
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

variable {f} (h : Gap f d) (ht : 1 ≤ t) (ha : Upper f A)

include h ht ha

theorem Gap.on_layer (hr : r ∈ levels f) (hx : x ∈ f.layer r) :
    ‖conjugateBlock f t A x - blocks f A x‖ ≤ pieceBound f * (t^(-d) * ‖A x‖) := by
  have hp := zero_lt_one.trans_le ht
  apply norm_by_pieces
  intro s hs
  rcases lt_trichotomy s r with hl|rfl|hl
  · rw [conjugate_below f ha hp hx hl,norm_zero]
    positivity
  · rw [conjugate_diag f A hp hx,norm_zero]
    positivity
  rw [map_sub,conjugate_piece f A hp hx,piece_layer f s (blocks_block f A _ _ hx),
    ite_eq_right hl.ne,sub_zero,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul (h.ratio ht hr hs hl) (piece_est f s (A x)) (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

theorem Gap.linear {K : ℝ} (hk : 0 ≤ K) (bound : ∀ x, ‖A x‖ ≤ K * ‖x‖) (x : V) :
    ‖conjugateBlock f t A x - blocks f A x‖ ≤
      pieceBound f ^ 2 * K * t^(-d) * ‖x‖ := by
  have hp := zero_lt_one.trans_le ht
  have hC := pieceBound_nonneg f
  apply le_trans (by_pieces f (conjugateBlock f t A - blocks f A)
    (show 0 ≤ pieceBound f * t^(-d) * K by positivity) _ x)
  · exact le_of_eq (by ring)
  intro r hr y hy
  rw [LinearMap.sub_apply]
  refine (h.on_layer ht ha hr hy).trans ?_
  rw [mul_assoc (pieceBound f * t^(-d)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound _) (by positivity)) hC

end QINilpotent.PaperI.Geometry
