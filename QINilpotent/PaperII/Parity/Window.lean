module

public import QINilpotent.PaperII.Parity.Coefficient

/-! A coefficient in the first quadrant depends only on the factors in
the rectangle below it. The comparison works with multiplicities. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

def window (P : Multiset Degree) (a b : ℤ) := P.filter (fun p => p.1 ≤ a ∧ p.2 ≤ b)

theorem Positive.window (h : Positive P) (a b : ℤ) : Positive (window P a b) :=
  h.sub (subset_of_le (filter_le _ _))

theorem truncate (h : Positive P) (hi : i ≤ a) (hj : j ≤ b) :
    coeff P i j = coeff (window P a b) i j := by
  induction P using Multiset.induction_on generalizing i j with
  | empty => rfl
  | cons p P ih =>
    rw [coeff_cons,ih h.tail hi hj]
    obtain ⟨x,y,_⟩ := h.head
    by_cases e : p.1 ≤ a ∧ p.2 ≤ b
    · have eq : window (p ::ₘ P) a b = p ::ₘ window P a b := filter_cons_of_pos _ e
      rw [eq,coeff_cons,← ih h.tail (show i-p.1 ≤ a by omega) (show j-p.2 ≤ b by omega)]
    · have eq : window (p ::ₘ P) a b = window P a b := filter_cons_of_neg _ e
      rw [eq,h.tail.outside (by omega),sub_zero]

theorem same_window (h : Positive P) (g : Positive Q)
    (c : ∀ x y, 0 ≤ x → x ≤ a → 0 ≤ y → y ≤ b → P.count (x,y) = Q.count (x,y)) :
    window P a b = window Q a b := by
  apply Multiset.ext.mpr
  rintro ⟨x,y⟩
  rw [window,window,count_filter,count_filter]
  by_cases m : 0 ≤ x ∧ 0 ≤ y
  · split
    · exact c x y m.1 (by tauto) m.2 (by tauto)
    · rfl
  have z (S : Multiset Degree) (p : Positive S) : S.count (x,y) = 0 :=
    count_eq_zero.mpr fun n => m ⟨(p _ n).1,(p _ n).2.1⟩
  rw [z _ h,z _ g]

theorem coeff_eq (h : Positive P) (g : Positive Q)
    (c : ∀ x y, 0 ≤ x → x ≤ i → 0 ≤ y → y ≤ j → P.count (x,y) = Q.count (x,y)) :
    coeff P i j = coeff Q i j := by
  rw [truncate h le_rfl le_rfl,truncate g le_rfl le_rfl,same_window h g c]

end QINilpotent.PaperII.Parity
