module

public import QINilpotent.PaperII.SerreGrading.Reflection

/-! The rank-one calculation along a string of degrees. Reversing the string interchanges the operators. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {a b : ℤ} {n m : ℕ} {x y : V}

structure Ladder (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  P : ℤ → Submodule K V
  w : ℤ
  E : End K V
  F : End K V
  up : ∀ {a x}, x ∈ P a → E x ∈ P (a+1)
  down : ∀ {a x}, x ∈ P a → F x ∈ P (a-1)
  comm : ∀ {a x}, x ∈ P a → E (F x) = F (E x) + ((w + 2*a : ℤ) : K) • x
  nilE : ∀ {a x}, x ∈ P a → ∃ n : ℕ, (E ^ n) x = 0
  nilF : ∀ {a x}, x ∈ P a → ∃ n : ℕ, (F ^ n) x = 0

namespace Ladder
variable (s : Ladder K V)

def reverse : Ladder K V where
  P a := s.P (-a)
  w := -s.w
  E := s.F
  F := s.E
  up := by
    intro a x h
    rw [show -(a+1) = -a-1 by ring]
    exact s.down h
  down := by
    intro a x h
    rw [show -(a-1) = -a+1 by ring]
    exact s.up h
  comm := by
    intro a x h
    rw [s.comm h,add_assoc,← add_smul,← Int.cast_add,
      show s.w + 2 * -a + (-s.w + 2 * a) = 0 by ring,Int.cast_zero,zero_smul,add_zero]
  nilE := fun h => s.nilF h
  nilF := fun h => s.nilE h

theorem down_pow (h : x ∈ s.P a) (n : ℕ) : (s.F ^ n) x ∈ s.P (a - n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,← sub_sub]
    exact s.down ih

theorem comm_pow (h : x ∈ s.P a) (n : ℕ) :
    s.E ((s.F ^ (n + 1)) x) = (s.F ^ (n + 1)) (s.E x) +
      (((n : K) + 1) * (((s.w + 2*a : ℤ) : K) - n)) • (s.F ^ n) x := by
  induction n with
  | zero => simpa using s.comm h
  | succ n ih =>
    rw [pow_succ' _ (n+1),mul_apply_eq_comp,s.comm (s.down_pow h (n+1)),ih,
      map_add,map_smul,mul_apply_eq_comp,add_assoc,← mul_apply_eq_comp,← pow_succ',
      show s.F ((s.F ^ n) x) = (s.F ^ (n + 1)) x by rw [pow_succ',mul_apply_eq_comp],
      ← add_smul]
    congr 2
    push_cast
    ring

end Ladder

end QINilpotent.PaperII.Serre
