module

public import QINilpotent.PaperII.Parity.Diagonal

/-! Remove the factor for x. The first row is minus the multiplicity,
and the end of the second row has no contributions beyond the last
possible pair of distinct first-row degrees. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

structure Above (P : Multiset Degree) : Prop where
  pos : Positive P
  high : ∀ p ∈ P, 0 < p.2

theorem Above.tail (h : Above (p ::ₘ P)) : Above P :=
  ⟨h.pos.tail,fun _ m => h.high _ (mem_cons_of_mem m)⟩

theorem Above.base (h : Above P) (i : ℤ) : coeff P i 0 = if i = 0 then 1 else 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [coeff_empty]
  | cons p P ih =>
    have := h.high _ (mem_cons_self _ _)
    rw [coeff_cons,ih h.tail,h.pos.tail.outside (by omega),sub_zero]

theorem Above.first (h : Above P) (i : ℤ) : coeff P i 1 = -(P.count (i,1) : ℤ) := by
  induction P using Multiset.induction_on with
  | empty => simp [coeff_empty]
  | cons p P ih =>
    have t := h.high _ (mem_cons_self _ _)
    rw [coeff_cons,ih h.tail,count_cons]
    by_cases e : p.2 = 1
    · rw [e,sub_self,h.tail.base]
      simp only [Prod.ext_iff, e, and_true, sub_eq_zero]
      split <;> simp
      omega
    rw [h.pos.tail.outside (i := i-p.1) (j := 1-p.2) (by omega),
      ite_eq_right (show (i,1) ≠ p from fun u => e (congrArg Prod.snd u.symm))]
    simp

theorem Above.second (h : Above P) (low : ∀ p ∈ P, p.2 = 1 → p.1 < m)
    (miss : (i,2) ∉ P) (hi : 2*m-1 ≤ i) : coeff P i 2 = 0 := by
  induction P using Multiset.induction_on with
  | empty => simp [coeff_empty]
  | cons p P ih =>
    have u := h.high _ (mem_cons_self _ _)
    have t := low _ (mem_cons_self _ _)
    rw [mem_cons,not_or] at miss
    rw [coeff_cons,ih h.tail (fun q a => low q (mem_cons_of_mem a)) miss.2,zero_sub,neg_eq_zero]
    rcases lt_trichotomy p.2 2 with l|l|l
    · rw [show 2-p.2 = 1 by omega,h.tail.first]
      have n : (i-p.1,1) ∉ P := by
        intro a
        have d := low _ (mem_cons_of_mem a) rfl
        dsimp only at d
        omega
      simp [count_eq_zero.mpr n]
    · rw [l,sub_self,h.tail.base]
      exact ite_eq_right (fun k => miss.1 (Prod.ext (sub_eq_zero.mp k) l.symm))
    exact h.pos.tail.outside (by omega)

end QINilpotent.PaperII.Parity
