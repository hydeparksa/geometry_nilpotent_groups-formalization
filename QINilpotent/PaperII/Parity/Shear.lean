module

public import QINilpotent.PaperII.Parity.Ladder

/-! Measure the deficit in the difference of the two exponents, then take
height above the lower supporting line. Each sloping pair contributes
two consecutive ranges of heights in the new coordinates. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}
    {d n r : ℕ} {D : ℤ}

def axial : ℕ → Multiset Degree
  | 0 => 0
  | r+1 => (0,(r:ℤ)+1) ::ₘ axial r

def sheared (D : ℤ) (r : ℕ) : ℕ → Multiset Degree
  | 0 => axial r
  | n+1 => (1,D-n) ::ₘ (1,D+n+1) ::ₘ sheared D r n

theorem axial_count (r : ℕ) (i j : ℤ) :
    (axial r).count (i,j) = if i = 0 ∧ 1 ≤ j ∧ j ≤ r then 1 else 0 := by
  induction r with
  | zero => rw [axial,count_zero,ite_eq_right (by omega)]
  | succ r ih =>
    rw [axial,count_cons,ih]
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

theorem sheared_count (D : ℤ) (r n : ℕ) (i j : ℤ) :
    (sheared D r n).count (i,j) =
      if (i = 0 ∧ 1 ≤ j ∧ j ≤ r) ∨ (i = 1 ∧ D-n < j ∧ j ≤ D+n) then 1 else 0 := by
  induction n with
  | zero =>
    rw [sheared,axial_count]
    split_ifs <;> omega
  | succ n ih =>
    rw [sheared,count_cons,count_cons,ih]
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

theorem sheared_positive (d r : ℕ) : Positive (sheared d r (d+1)) := by
  rintro ⟨i,j⟩ h
  rw [← count_pos,sheared_count] at h
  dsimp only
  split at h <;> omega

theorem axial_coeff (D : ℤ) (r : ℕ) (i j : ℤ) :
    coeff (diagonals r) i j = coeff (axial r) (j-i) (j+D*(j-i)) := by
  induction r generalizing i j with
  | zero =>
    rw [diagonals,axial,coeff_empty,coeff_empty]
    have eq : i = 0 ∧ j = 0 ↔ j-i = 0 ∧ j+D*(j-i) = 0 := by
      constructor
      · rintro ⟨rfl,rfl⟩
        simp
      · rintro ⟨a,b⟩
        rw [a,mul_zero] at b
        omega
    simp only [eq]
  | succ r ih =>
    rw [diagonals,axial,coeff_cons,coeff_cons,ih,ih]
    dsimp only
    rw [show j-(r+1)-(i-(r+1)) = j-i by omega,sub_zero]
    congr 2
    ring

end QINilpotent.PaperII.Parity
