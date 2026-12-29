module

public import QINilpotent.PaperII.Parity.Window
public import QINilpotent.PaperII.Parity.Telescope
public import Mathlib.Tactic.IntervalCases

/-! The first two rows determine the initial square, except at (2,2).
When this last bidegree is present we use the two diagonal factors.
Otherwise the corner coefficient can be computed directly. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

structure Edge (P : Multiset Degree) (m : ℕ) : Prop where
  pos : Positive P
  length : 2 ≤ m
  swap : ∀ i j, P.count (i,j) = P.count (j,i)
  axis : ∀ i, P.count (i,0) = if i = 1 then 1 else 0
  row : ∀ i, P.count (i,1) = if 0 ≤ i ∧ i ≤ (m : ℤ) then 1 else 0

def initial : Multiset Degree :=
  (1,0) ::ₘ (0,1) ::ₘ (1,1) ::ₘ (2,1) ::ₘ (1,2) ::ₘ 0

theorem Edge.low (h : Edge P m) (z : (2,2) ∉ P) : coeff P 2 2 = 1 := by
  have trip := h.length
  have a : ∀ x, 0 ≤ x → x ≤ 2 → P.count (x,1) = 1 :=
    fun x u v => by rw [h.row,ite_eq_left (by omega)]
  have c : coeff P 2 2 = coeff initial 2 2 := by
    refine coeff_eq h.pos (by simp [Positive,initial]) ?_
    intro x y x0 hx y0 hy
    interval_cases x <;> interval_cases y
    · rw [h.axis]; decide
    · rw [a _ (by decide) (by decide)]; decide
    · rw [h.swap,h.axis]; decide
    · rw [h.axis]; decide
    · rw [a _ (by decide) (by decide)]; decide
    · rw [h.swap,a _ (by decide) (by decide)]; decide
    · rw [h.axis]; decide
    · rw [a _ (by decide) (by decide)]; decide
    · rw [count_eq_zero.mpr z]; decide
  rw [c]
  decide

theorem Edge.large (h : Edge P m) : 2 < P.sum.1 := by
  have d := h.length
  have m : (2,1) ∈ P := by
    rw [← count_pos,h.row,ite_eq_left (by omega)]
    decide
  have u : (1,0) ∈ P := by rw [← count_pos,h.axis]; decide
  obtain ⟨Q,e⟩ := exists_cons_of_mem m
  rw [e] at u
  obtain ⟨R,f⟩ := exists_cons_of_mem ((mem_cons.mp u).resolve_left (by decide))
  have p := h.pos
  rw [e,f] at p ⊢
  have := p.tail.tail.weights
  simp only [sum_cons,Prod.fst_add]
  omega

theorem Edge.diagonal (h : Edge P m) : Diagonal P := by
  by_cases z : (2,2) ∈ P
  · have := h.length
    apply two_factors h.pos _ z
    rw [← count_pos,h.row,ite_eq_left (by omega)]
    decide
  exact ⟨2,by decide,h.large,by rw [h.low z]; decide⟩

end QINilpotent.PaperII.Parity
