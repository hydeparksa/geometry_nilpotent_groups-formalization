module

public import QINilpotent.PaperII.Serre.Diagonal

/-! The variation on a repeated commutator when its first generator is lowered. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}
    {D : LieDerivation K L L} {r s : K}

theorem eigen_lie (f : D x = r • x) (g : D y = s • y) :
    D ⁅x,y⁆ = (r+s) • ⁅x,y⁆ := by
  rw [LieDerivation.apply_lie_eq_sub,f,g,lie_smul,lie_smul,← lie_skew y x,smul_neg,
    sub_neg_eq_add,add_smul,add_comm]

theorem eigen_iter (f : D x = r • x) (g : D y = s • y) (n : ℕ) :
    D (iter x n y) = (n*r+s) • iter x n y := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iter_step,eigen_lie f ih]
    congr 1
    push_cast
    ring

namespace Jet

def pure (D : LieDerivation K L L) (x : L) : Jet D := ⟨x,0,0⟩
def marked (D : LieDerivation K L L) (x : L) : Jet D := ⟨x,0,-1⟩

theorem repeated (f : D x = (2:K) • x) (g : D y = s • y) (n : ℕ) :
    iter (marked D x) (n+1) (pure D y) =
      (⟨iter x (n+1) y,-(((n:K)+1)*(s+n)) • iter x n y,0⟩ : Jet D) := by
  induction n with
  | zero =>
    rw [iter_step,iter_zero]
    simp [marked,pure,lie,g,iter_step]
  | succ n ih =>
    rw [iter_step,ih,lie]
    simp only [marked,zero_lie,add_zero,neg_one_smul,zero_smul,sub_zero,lie_smul,
      eigen_iter f g]
    rw [← iter_step x y n,← neg_smul,← add_smul]
    congr 2
    push_cast
    ring

end Jet

namespace Jet

theorem untouched (D : LieDerivation K L L) (x y : L) (n : ℕ) :
    iter (pure D x) n (pure D y) = pure D (iter x n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_step,ih,iter_step]
    simp [pure,lie]

theorem final_once (D : LieDerivation K L L) (x y : L) :
    iter (pure D x) 1 (marked D y) = ⟨⁅x,y⁆,D x,0⟩ := by
  rw [iter_step,iter_zero]
  simp [pure,marked,lie]

theorem final_many (f : D x = r • x) (y : L) (n : ℕ) :
    iter (pure D x) (n+2) (marked D y) = pure D (iter x (n+2) y) := by
  induction n with
  | zero =>
    rw [iter_step,final_once]
    simp [pure,lie,f,iter_step]
  | succ n ih =>
    rw [iter_step,ih,iter_step]
    simp [pure,lie]
    rfl

end Jet

end QINilpotent.PaperII.Serre
