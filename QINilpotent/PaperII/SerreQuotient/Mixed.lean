module

public import QINilpotent.PaperII.SerreQuotient.Highest

/-! The two mixed iterated commutators in the semidirect sum. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L M : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieRing M] [LieAlgebra K M]
    [DecidableEq ι] {A : Datum ι} {o : ι} {i j : Node o} {u v : Positive K A}
    {s : Chevalley K (A.base o) L} {τ : L →ₗ⁅K⁆ LieDerivation K M M}
attribute [local instance 100] LieRing.ofAssociativeRing

theorem right_left (τ : L →ₗ⁅K⁆ LieDerivation K M M) (z : L) (x : M) :
    ⁅inr τ z,inl τ x⁆ = inl τ (τ z x) := by
  simp

theorem right_power (τ : L →ₗ⁅K⁆ LieDerivation K M M) (z : L) (x : M) (n : ℕ) :
    iter (inr τ z) n (inl τ x) = inl τ (((τ z).toLinearMap ^ n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_step,ih,right_left,pow_succ',mul_apply_eq_comp]
    rfl

theorem left_power (τ : L →ₗ⁅K⁆ LieDerivation K M M) (x : M) (z : L) (n : ℕ) :
    iter (inl τ x) (n+1) (inr τ z) = -inl τ (iter x n (τ z x)) := by
  induction n with
  | zero => rw [iter_step,iter_zero,iter_zero,← lie_skew,right_left]
  | succ n ih =>
    rw [iter_step,ih,lie_neg,iter_step,LieHom.map_lie]

namespace Highest
variable (B : Highest A o s τ)

def images (j : ι) : M ⋊⁅τ⁆ L :=
  if h : j = o then inl τ B.x else inr τ (s.X ⟨j,h⟩)

theorem images_extra : B.images o = inl τ B.x := by simp [images]

theorem images_old (i : Node o) : B.images i.val = inr τ (s.X i) := by
  simp [images,i.property]

theorem row_zero (i : Node o) :
    iter (B.images o) (A.bond o i.val + 1) (B.images i.val) = 0 := by
  rw [B.images_extra,B.images_old,left_power,B.row,map_zero,neg_zero]

theorem column_zero [Fintype ι] [CharZero K] (p : PositiveDatum (A.base o))
    (g : s.generated = ⊤) (i : Node o) :
    iter (B.images i.val) (A.bond i.val o + 1) (B.images o) = 0 := by
  rw [B.images_old,B.images_extra,right_power,B.column p g,map_zero]

end Highest

end QINilpotent.PaperII.Serre
