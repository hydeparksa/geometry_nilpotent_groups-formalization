module

public import Mathlib.Algebra.Order.Ring.Int
public import QINilpotent.PaperII.Parity.Coefficient

/-! Divisibility by a binomial may be read along a ray in the exponent
lattice. If all the positive coefficients on the ray disappeared, the
quotient would have constant coefficient one all the way along it. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}

def Diagonal (P : Multiset Degree) : Prop :=
  ∃ k : ℤ, 0 < k ∧ k < P.sum.1 ∧ coeff P k k ≠ 0

def Unequal (P : Multiset Degree) : Prop :=
  ∃ u v : ℤ, v < u ∧ Even u ∧ Even v ∧ coeff P u v ≠ 0

def Witnesses (P : Multiset Degree) : Prop :=
  ∃ k u v : ℤ, 0 < k ∧ k < P.sum.1 ∧ coeff P k k ≠ 0 ∧ v < u ∧ coeff P u v ≠ 0 ∧
    ((Even u ∧ Even v) ∨ (k = 3 ∧ u = 3 ∧ v = 1))

theorem witnesses (d : Diagonal P) (e : Unequal P) : Witnesses P := by
  obtain ⟨k,hk,hk',c⟩ := d
  obtain ⟨u,v,lt,h,g,b⟩ := e
  exact ⟨k,u,v,hk,hk',c,lt,b,Or.inl ⟨h,g⟩⟩

theorem even_factor (h : Positive P) (m : (a,b) ∈ P) (d : b < a)
    (x : Even a) (y : Even b) : Unequal P := by
  obtain ⟨Q,rfl⟩ := exists_cons_of_mem m
  have pos := h.head
  change 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b at pos
  by_contra no
  have constant (n : ℕ) : coeff Q (n*a) (n*b) = 1 := by
    induction n with
    | zero => simpa only [Nat.cast_zero,zero_mul] using h.tail.constant
    | succ n ih =>
      have lt : (n+1 : ℤ) * b < (n+1 : ℤ) * a :=
        mul_lt_mul_of_pos_left d (by omega)
      have eq : coeff ((a,b) ::ₘ Q) ((n+1)*a) ((n+1)*b) = 0 :=
        by_contra fun e => no ⟨_,_,lt,x.mul_left _,y.mul_left _,e⟩
      rw [coeff_cons,show (n+1 : ℤ) * a - (a,b).1 = n*a by simp [add_mul],
        show (n+1 : ℤ) * b - (a,b).2 = n*b by simp [add_mul],ih] at eq
      rw [Nat.cast_succ]
      omega
  have big := constant (Q.sum.1.toNat + 1)
  have lower := le_mul_of_one_le_right (show (0 : ℤ) ≤ ↑(Q.sum.1.toNat+1 : ℕ) by omega)
    (show 1 ≤ a by omega)
  rw [h.tail.outside (by omega)] at big
  contradiction

/-- The two diagonal factors force an interior diagonal coefficient.
The recurrence is the coefficient version of the double root at one. -/
theorem two_factors (h : Positive P) (u : (1,1) ∈ P) (v : (2,2) ∈ P) : Diagonal P := by
  obtain ⟨Q,rfl⟩ := exists_cons_of_mem u
  obtain ⟨R,rfl⟩ := exists_cons_of_mem ((mem_cons.mp v).resolve_left (by decide))
  let p := ((1,1) ::ₘ (2,2) ::ₘ R).sum.1
  have ep : p = 3 + R.sum.1 := by simp [p]; omega
  by_contra no
  have unit (k : ℕ) (hk : (k : ℤ) < p) : coeff ((2,2) ::ₘ R) k k = 1 := by
    induction k with
    | zero => exact h.tail.constant
    | succ k ih =>
      have e : coeff ((1,1) ::ₘ (2,2) ::ₘ R) (k+1) (k+1) = 0 :=
        by_contra fun n => no ⟨_,by omega,by simpa [p] using hk,n⟩
      rw [coeff_cons,show (↑k : ℤ)+1-(1,1).1 = ↑k by simp,ih (by omega)] at e
      rw [Nat.cast_succ]
      exact sub_eq_zero.mp e
  have pos (k : ℕ) (hk : (k : ℤ) < p) : 0 < coeff R k k := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have e := unit k hk
      rw [coeff_cons] at e
      dsimp only at e
      by_cases t : 2 ≤ k
      · have d := ih (k-2) (by omega) (by omega)
        rw [show (↑(k-2 : ℕ) : ℤ) = ↑k - 2 by omega] at d
        omega
      rw [h.tail.tail.outside (i := (k:ℤ)-(2,2).1) (j := (k:ℤ)-(2,2).2) (by omega)] at e
      omega
  have d := pos (R.sum.1.toNat+1) (by have := h.tail.tail.weights; omega)
  rw [h.tail.tail.outside (by omega)] at d
  exact lt_irrefl _ d

end QINilpotent.PaperII.Parity
