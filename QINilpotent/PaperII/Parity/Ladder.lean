module

public import QINilpotent.PaperII.Parity.Coefficient

/-! The list forced by the two cubic relations. There are n pairs of odd
degrees and r even degrees. In the notation of the manuscript n = d + 1. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}
    {d n r : ℕ} {D : ℤ}

def diagonals : ℕ → Multiset Degree
  | 0 => 0
  | n+1 => ((n:ℤ)+1,n+1) ::ₘ diagonals n

def ladder (r : ℕ) : ℕ → Multiset Degree
  | 0 => diagonals r
  | n+1 => ((n:ℤ)+1,n) ::ₘ ((n:ℤ),n+1) ::ₘ ladder r n

def cornerHeight : ℕ → ℤ
  | 0 => 0
  | n+1 => cornerHeight n + n

theorem height_nonneg (n : ℕ) : 0 ≤ cornerHeight n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cornerHeight]; omega

theorem diagonal_count (r : ℕ) (i j : ℤ) :
    (diagonals r).count (i,j) = if i = j ∧ 1 ≤ i ∧ i ≤ r then 1 else 0 := by
  induction r with
  | zero => rw [diagonals,count_zero,ite_eq_right (by omega)]
  | succ r ih =>
    rw [diagonals,count_cons,ih]
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

theorem ladder_count (r n : ℕ) (i j : ℤ) :
    (ladder r n).count (i,j) =
      if (i = j ∧ 1 ≤ i ∧ i ≤ r) ∨ (i = j+1 ∧ 0 ≤ j ∧ j < n) ∨
        (j = i+1 ∧ 0 ≤ i ∧ i < n) then 1 else 0 := by
  induction n with
  | zero =>
    rw [ladder,diagonal_count]
    split_ifs <;> omega
  | succ n ih =>
    rw [ladder,count_cons,count_cons,ih]
    simp only [Prod.mk.injEq]
    split_ifs <;> omega

end QINilpotent.PaperII.Parity
