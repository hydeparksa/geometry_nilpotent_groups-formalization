module

public import QINilpotent.PaperII.Parity.Shear

/-! Replacing each factor of positive difference by the factor for its
opposite shifts the origin to the extreme corner and contributes one
minus sign. The change of lattice coordinates is unimodular. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

variable {P Q : Multiset Degree} {a b i j : ℤ}
    {p : Degree} {m k : ℕ}
    {d n r : ℕ} {D : ℤ}

theorem change_coeff (D : ℤ) (r n : ℕ) (i j : ℤ) :
    coeff (ladder r n) i j = (-1 : ℤ)^n *
      coeff (sheared D r n) (n+j-i) (j - cornerHeight n + D*(n+j-i)) := by
  induction n generalizing i j with
  | zero => simpa [ladder,sheared,cornerHeight] using axial_coeff D r i j
  | succ n ih =>
    rw [ladder,sheared,cornerHeight,pow_succ]
    simp only [coeff_cons,ih,Nat.cast_succ]
    ring_nf

theorem corner_nonzero (d r : ℕ) {u v : ℤ}
    (h : coeff (sheared d r (d+1)) u v ≠ 0) :
    let j := cornerHeight (d+1) - d*u + v
    coeff (ladder r (d+1)) (d+1+j-u) j ≠ 0 := by
  dsimp only
  rw [change_coeff d]
  apply mul_ne_zero (pow_ne_zero _ (by decide : (-1:ℤ) ≠ 0))
  simp only [Nat.cast_succ]
  ring_nf at h ⊢
  exact h

end QINilpotent.PaperII.Parity
