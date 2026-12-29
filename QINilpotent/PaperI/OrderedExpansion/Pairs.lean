module

public import QINilpotent.PaperI.OrderedExpansion.Readout

/-! For a second reading the only nonregular pair on an available line
consists of that line and its own regular coordinate. For a missing
reader only the missing radical block can occur. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Module Traces Transport


namespace Ordered

variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype ι] [DecidableEq ι] {F : Transport.Frame T ι}

structure Prices (F : Transport.Frame T ι) where
  regular : ι → ℝ
  block : ℝ
  line : Have F → ℝ

theorem inr_radical (j : Axis F ⊕ Have F) : vectors F (.inr j) ∈ radical T := by
  cases j with
  | inl k => exact piece_mem F k
  | inr l => exact square_radical F l

namespace Prices

variable (p : Prices F) {d : ℝ}

def cost : Components F → ℝ := Sum.elim p.regular (Sum.elim (fun _ => p.block) p.line)

theorem pair (red : Reduced T) (x : U) (rr : ∀ i j, p.regular i + p.regular j < d)
    (rb : ∀ i k, T.T x (F.e i) (piece F k) ≠ 0 → p.regular i + p.block < d)
    (rs : ∀ i (l : Have F), T.T x (F.e i) (square F l) ≠ 0 → p.regular i + p.line l < d)
    (j k : Components F) (ne : T.T x (vectors F j) (vectors F k) ≠ 0) :
    p.cost j + p.cost k < d := by
  have one (i : ι) (s : Axis F ⊕ Have F) (h : T.T x (F.e i) (vectors F (.inr s)) ≠ 0) :
      p.regular i + p.cost (.inr s) < d := by
    cases s with
    | inl k => exact rb i k h
    | inr l => exact rs i l h
  rcases j with i | i <;> rcases k with j | j
  · exact rr i j
  · exact one i j ne
  · rw [add_comm]
    exact one j i fun he => ne ((T.skew x _ _).trans ((congrArg Neg.neg he).trans neg_zero))
  · exact (ne (red.lrr _ (inr_radical i) (inr_radical j))).elim

theorem line_some (red : Reduced T) (l : Have F)
    (rr : ∀ i j, p.regular i + p.regular j < d) (own : p.regular l + p.line l < d)
    (j k : Components F) (ne : T.T (F.e l) (vectors F j) (vectors F k) ≠ 0) :
    p.cost j + p.cost k < d := by
  refine p.pair red _ rr (fun i b h => (h (piece_left F b l i)).elim) ?_ j k ne
  intro i t ht
  have eq : l.val = t.val ∧ i = t.val :=
    by_contra fun he => ht ((square_entry F t.property _ _).trans (ite_eq_right he))
  have elt := Subtype.ext eq.1
  subst t
  rwa [eq.2]

theorem missing (red : Reduced T) (l : Miss F)
    (rr : ∀ i j, p.regular i + p.regular j < d) (rb : ∀ i, p.regular i + p.block < d)
    (j k : Components F) (ne : T.T (F.e l) (vectors F j) (vectors F k) ≠ 0) :
    p.cost j + p.cost k < d := by
  refine p.pair red _ rr (fun i _ _ => rb i) ?_ j k ne
  intro i s hs
  have ns : l.val ≠ s.val := fun e => l.property (e.symm ▸ s.property)
  exact (hs ((square_entry F s.property _ _).trans (ite_eq_right fun e => ns e.1))).elim

end Prices

end Ordered

end QINilpotent.PaperI
