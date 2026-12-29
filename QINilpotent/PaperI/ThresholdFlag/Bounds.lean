module

public import QINilpotent.PaperI.ThresholdFlag.Common

/-! The length of every projected primitive is controlled by one value of the growth envelope. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)
variable {ι : Type*} [Fintype ι]
open Frequency

namespace Flag
variable (F : Flag e S ι)

variable {w : ℝ → ℝ} {a : ι → ℝ} {α : L → E} {p : E}

theorem piece_bound (j : ℕ) (i : ι) (hα : Growth e S (F.X i) (α (F.X i)) w (a i))
    (d : S.HasD e (F.X i) p ((F.cuts hS j).P (α (F.X i)))) :
    ‖(F.band hS j i).piece.P p‖ ≤ factor * (a i * w (radius j)) := by
  let R := (F.band hS j i).piece
  refine (F.band hS j i).control (radius_pos j) (R.mem p) fun t ht => ?_
  have hd := d.proj R
  rw [nested (F.below hS j i)] at hd
  rw [primitive_proj hS R hd]
  exact (proj_norm _ _).trans (hα _ (radius_one j) _ ht)

theorem bound (j : ℕ) (hα : ∀ i, Growth e S (F.X i) (α (F.X i)) w (a i))
    (hp : p ∈ (F.cuts hS j).W) (d : ∀ Y, S.HasD e Y p ((F.cuts hS j).P (α Y))) :
    ‖p‖ ≤ (factor * ∑ i, a i) * w (radius j) := by
  have he := (F.cuts hS j).eq hp
  rw [F.proj] at he
  rw [← he,mul_assoc,Finset.sum_mul,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    F.piece_bound hS j i (hα i) (d (F.X i)))

end Flag

end Threshold

end QINilpotent.PaperI
