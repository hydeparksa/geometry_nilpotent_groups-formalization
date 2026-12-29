module

public import QINilpotent.PaperII.ImageWords.Raise

/-! The vertical kernel is orthogonal to the whole projection of the paired span. -/
@[expose] public section
namespace QINilpotent.PaperII.Images
open Module Set

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {r : Rules ι} {a : Peak r V} {b : Peak r W} {v u : V} {w z : W}
namespace Linked
variable {l : Dual ℝ V} {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (p : a.Highest l) (q : b.Positive B)
include p q

theorem initial (h : Linked a b v w) : B b.top w = l v * B b.top b.top := by
  induction h with
  | start => rw [p.1,one_mul]
  | zero => rw [map_zero,map_zero,zero_mul]
  | add _ _ h k => rw [map_add,map_add,h,k,add_mul]
  | scale t _ h => rw [map_smul,map_smul,h,smul_eq_mul,smul_eq_mul,mul_assoc]
  | step i _ _ => rw [p.2,q.2.2,b.killed,map_zero,LinearMap.zero_apply,zero_mul]

theorem orthogonal (h : Linked a b v w) : ∀ z, Linked a b 0 z → B z w = 0 := by
  induction h with
  | start =>
    intro z hz
    rw [q.2.1,hz.initial p q,map_zero,zero_mul]
  | zero => intro z _; rw [map_zero]
  | add _ _ h k => intro z hz; rw [map_add,h z hz,k z hz,add_zero]
  | scale t _ h => intro z hz; rw [map_smul,h z hz,smul_zero]
  | step i _ h =>
    intro z hz
    have r := hz.raise i
    rw [map_zero] at r
    rw [q.2.2,h _ r]

theorem unique (h : Linked a b v w) (g : Linked a b v z) : w = z := by
  have t := h.sub g
  rw [sub_self] at t
  exact sub_eq_zero.mp (q.1 _ (t.orthogonal p q _ t))

end Linked

end QINilpotent.PaperII.Images
