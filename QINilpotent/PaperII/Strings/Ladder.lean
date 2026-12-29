module

public import QINilpotent.PaperII.Roots.Norm

/-! The string calculation for a lowering operator and its
raising operator, both on vectors and in the commutator representation. -/
@[expose] public section
namespace QINilpotent.PaperII.Strings
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {E F H : Module.End ℝ W} {u v : W} {q : ℝ} {k n : ℕ}

structure Ladder (F E H : Module.End ℝ W) : Prop where
  ef : ∀ a, E (F a) = F (E a) + H a
  hf : ∀ a, H (F a) = F (H a) - (2 : ℝ) • F a
  he : ∀ a, H (E a) = E (H a) + (2 : ℝ) • E a

theorem Ladder.opposite (p : Ladder F E H) : Ladder E F (-H) where
  ef := fun a => by rw [p.ef,LinearMap.neg_apply,add_neg_cancel_right]
  hf := fun a => by rw [LinearMap.neg_apply,p.he,LinearMap.neg_apply,map_neg,neg_add_rev,sub_eq_add_neg,add_comm]
  he := fun a => by rw [LinearMap.neg_apply,p.hf,LinearMap.neg_apply,map_neg,neg_sub,sub_eq_neg_add]

theorem step (F : Module.End ℝ W) (u : W) (k : ℕ) :
    (F ^ (k+1)) u = F ((F ^ k) u) := by rw [pow_succ']; rfl

theorem Ladder.weight (p : Ladder F E H) (h : H u = q • u) (k : ℕ) :
    H ((F ^ k) u) = (q - 2 * k) • (F ^ k) u := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [step,p.hf,ih,map_smul,← sub_smul,Nat.cast_succ]
    congr 1
    ring

theorem Ladder.string (p : Ladder F E H) (h : H u = q • u) (z : E u = 0) (k : ℕ) :
    E ((F ^ (k+1)) u) = ((k+1 : ℝ) * (q-k)) • (F ^ k) u := by
  induction k with
  | zero => simp [p.ef,z,h]
  | succ k ih =>
    rw [step F u (k+1),p.ef,ih,p.weight h,map_smul,← step,← add_smul]
    push_cast
    congr 1
    ring

end QINilpotent.PaperII.Strings
