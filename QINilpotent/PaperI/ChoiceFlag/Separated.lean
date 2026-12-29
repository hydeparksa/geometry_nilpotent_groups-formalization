module

public import QINilpotent.PaperI.ChoiceFlag.Mean

/-! Well-separated angular cuts are nested. The comparison only uses two norm bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
open Threshold Frequency Real
variable {r t : ℝ} (B : Band hS e M Y r) (A : Band hS e M Y t)

include B

theorem universal_band (h : Universal M) : Universal B.piece := by
  intro R
  apply B.stable _ _ (h R)
  exact ContinuousLinearMap.ext fun _ => (mean_comm hS R).symm

include A
theorem disjoint (hr : 0 < r) (ht : 0 < t) (lt : factor * r < sin 1 * t)
    (hx : x ∈ B.piece.W) (ho : x ∈ A.piece.Wᗮ) : x = 0 := by
  by_contra hn
  have he := A.rest (B.sub hx)
  rw [A.piece.kill ho,zero_sub,norm_neg,le_inv_mul_iff₀ gain] at he
  have hh := he.trans (decay B hr ht hx)
  rw [← mul_div_assoc,le_div_iff₀ ht] at hh
  exact (not_le_of_gt (mul_lt_mul_of_pos_right lt (norm_pos_iff.mpr hn))) (by
    linarith)

theorem included (hr : 0 < r) (ht : 0 < t) (lt : factor * r < sin 1 * t)
    (h : Universal M) : B.piece.W ≤ A.piece.W := by
  intro x hx
  have hu := universal_band B h A.piece hx
  have he := disjoint B A hr ht lt (B.piece.W.sub_mem hx hu) (A.piece.rest x)
  exact (sub_eq_zero.mp he).symm ▸ A.piece.mem x

end QINilpotent.PaperI.Choices
