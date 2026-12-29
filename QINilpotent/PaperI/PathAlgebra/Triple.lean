module

public import QINilpotent.PaperI.PathAlgebra.Top

/-! The only term with three unrestricted first inputs is the actual triple on the chosen first section. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
    {C : Submodule ℝ U}
variable {V q} (h : Fast V q C) {x y a b c : H}
include h

theorem Fast.double_left (hx : x ∈ N) (hy : y ∈ N) (ha : a ∈ N) :
    q ⁅tail₂ V x,⁅y,a⁆⁆ = q ⁅slow₂ V q x,⁅slow₁ V C y,slow₁ V C a⁆⁆ := by
  have he := silent_bracket q (tail_mem V hx) (h.drop₂ hy ha)
  have he' := silent_bracket q (lie_mem_lie (slow₁_mem V C y) (slow₁_mem V C a)) (fast₂ V q x)
  rw [lie_sub,map_sub,sub_eq_zero] at he
  rw [lie_sub,map_sub,sub_eq_zero] at he'
  rw [he,← lie_skew (tail₂ V x),← lie_skew (slow₂ V q x),map_neg,map_neg,he']

theorem Fast.double_right (x y : H) (ha : a ∈ N) :
    q ⁅head₁ V x,⁅head₁ V y,tail₂ V a⁆⁆ = q ⁅slow₁ V C x,⁅slow₁ V C y,slow₂ V q a⁆⁆ :=
  h.remove₄ (head_mem V _) (lie_mem_lie (head_mem V _) (tail_mem V ha))
    (slow₁_mem V C _) (fast_head V C x)
    (h.remove₃ (head_mem V _) (tail_mem V ha) (slow₁_mem V C _) (fast_head V C y) (fast₂ V q a))

theorem Fast.top_double (hx : x ∈ N) (hy : y ∈ N) (ha : a ∈ N) :
    q ⁅x,⁅y,a⁆⁆ = (tensor V q).T (V.p x) (V.p y) (V.p a) +
      (q ⁅slow₂ V q x,⁅slow₁ V C y,slow₁ V C a⁆⁆ +
        q ⁅slow₁ V C x,⁅slow₁ V C y,slow₂ V q a⁆⁆ -
        q ⁅slow₁ V C x,⁅slow₁ V C a,slow₂ V q y⁆⁆) := by
  conv_lhs => rw [← head_tail V x,add_lie,map_add,h.double_left hx hy ha]
  have hi := (h.high_pair (tail_mem V hy) (tail_mem V ha)).2 _ (head_mem V x)
  have hh : q ⁅head₁ V x,⁅y,a⁆⁆ =
      (tensor V q).T (V.p x) (V.p y) (V.p a) +
      q ⁅slow₁ V C x,⁅slow₁ V C y,slow₂ V q a⁆⁆ -
      q ⁅slow₁ V C x,⁅slow₁ V C a,slow₂ V q y⁆⁆ := by
    conv_lhs => rw [← head_tail V y,← head_tail V a]
    simp only [add_lie,lie_add,map_add]
    rw [← lie_skew (tail₂ V y) (head₁ V a),lie_neg,map_neg,hi,h.double_right _ _ ha,h.double_right _ _ hy,
      add_zero,sub_eq_add_neg]
    rw [add_right_comm]
    rfl
  rw [hh]
  abel

end QINilpotent.PaperI.Detection
