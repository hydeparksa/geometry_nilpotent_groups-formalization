module

public import QINilpotent.PaperI.OrderedExpansion.Pairs

/-! The area with the original marking uses no available passive line.
Every nonzero cubic term has at least two regular factors. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}

theorem FrameList.vanish {α : Type*} (A : FrameList F α) (s : Have F) (a : α) :
    F.x s (A.mark a) = 0 := by
  rcases A.cover a with ha | ⟨j,rfl⟩
  · exact F.vanish _ _ ha
  have ne : s.val ≠ j.val := fun e => j.property (e ▸ s.property)
  rw [A.section_eq,F.eval,ite_eq_right ne]

theorem FrameList.area_zero {α : Type*} (A : FrameList F α) (s : Have F) (a : α) (j : ι) :
    T.T (F.e j) (square F s) (A.mark a) = 0 := by
  rw [T.skew,passive_formula F (square_passive F _),diagonal_apply,square_diag F s.property]
  by_cases e : j = s.val
  · rw [e,A.vanish,zero_mul,neg_zero]
  rw [ite_eq_right e,mul_zero,neg_zero]

namespace Prices

variable (p : Prices F) {d : ℝ}

theorem middle (red : Reduced T) {α : Type*} (A : FrameList F α) (a : α)
    (rr : ∀ i j, p.regular i + p.regular j < d) (rb : ∀ i, p.regular i + p.block < d)
    (j k : Components F) (ne : T.T (vectors F j) (vectors F k) (A.mark a) ≠ 0) :
    p.cost j + p.cost k < d := by
  rcases j with i | i <;> rcases k with j | j
  · exact rr i j
  · rcases j with b|s
    · exact rb i
    exact (ne (A.area_zero s a i)).elim
  · rcases i with b|s
    · exact (add_comm _ _).trans_lt (rb j)
    exact (ne (T.mem_first.mp (square_passive F s) _ _)).elim
  exact (ne (red.rrl (inr_radical i) (inr_radical j) _)).elim

theorem cubic (red : Reduced T) (lt : ∀ i j k, p.regular i + p.regular j + p.cost k < d)
    (i j k : Components F) (ne : T.T (vectors F i) (vectors F j) (vectors F k) ≠ 0) :
    p.cost i + p.cost j + p.cost k < d := by
  rcases i with i|i <;> rcases j with j|j
  · exact lt i j k
  · rcases k with k|k
    · rw [add_right_comm]; exact lt i k _
    exact (ne (red.lrr _ (inr_radical j) (inr_radical k))).elim
  · rcases k with k|k
    · rw [add_assoc,add_comm]; exact lt j k _
    exact (ne (red _ (inr_radical i) _ _ (inr_radical k))).elim
  exact (ne (red.rrl (inr_radical i) (inr_radical j) _)).elim

end Prices

end Ordered

end QINilpotent.PaperI
