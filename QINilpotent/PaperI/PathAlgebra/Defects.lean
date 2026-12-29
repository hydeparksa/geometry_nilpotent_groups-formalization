module

public import QINilpotent.PaperI.PathAlgebra.Discard

/-! The mixed terms in the projected second and third components of a product. -/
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

omit h in
theorem read₂_bracket (V : Piece N (second N) U) (hx : x ∈ N) (hy : y ∈ N) :
    read₂ V T ⁅x,y⁆ = beta V T (V.p x) (V.p y) := by
  rw [read₂,LinearMap.comp_apply,tail_fixed V (lie_mem_lie hx hy),beta_proj V T hx hy]

theorem Fast.slow₂_bracket (hx : x ∈ N) (hy : y ∈ N) :
    slow₂ V q ⁅x,y⁆ = slow₂ V q ⁅slow₁ V C x,slow₁ V C y⁆ := by
  rw [← sub_eq_zero,← map_sub]
  exact slow₂_kill V q (h.drop₂ hx hy)

theorem Fast.slow₃_double (hx : x ∈ N) (hy : y ∈ N) (ha : a ∈ N) :
    slow₃ V T q ⁅x,⁅y,a⁆⁆ =
      slow₃ V T q ⁅slow₁ V C x,⁅slow₁ V C y,slow₁ V C a⁆⁆ := by
  rw [← sub_eq_zero,← map_sub]
  exact slow₃_kill V T q (h.drop₃ hx hy ha)

theorem Fast.slow₃_mixed (hy : y ∈ N) (x : H) :
    slow₃ V T q ⁅head₁ V x,tail₂ V y⁆ = slow₃ V T q ⁅slow₁ V C x,slow₂ V q y⁆ := by
  rw [← sub_eq_zero,← map_sub]
  exact slow₃_kill V T q (h.remove₃ (head_mem V _) (tail_mem V hy) (slow₁_mem V C _)
    (fast_head V C x) (fast₂ V q y))

theorem Fast.slow₃_bracket (hx : x ∈ N) (hy : y ∈ N) :
    slow₃ V T q ⁅x,y⁆ = slow₃ V T q ⁅head₁ V x,head₁ V y⁆ +
      slow₃ V T q ⁅slow₁ V C x,slow₂ V q y⁆ - slow₃ V T q ⁅slow₁ V C y,slow₂ V q x⁆ := by
  conv_lhs => rw [← head_tail V x,← head_tail V y]
  rw [add_lie,lie_add,lie_add,← lie_skew (tail₂ V x) (head₁ V y),
    map_add,map_add,map_add,map_neg,slow₃_kill V T q (h.high_pair (tail_mem V hx) (tail_mem V hy)),
    h.slow₃_mixed T hy,h.slow₃_mixed T hx,add_zero,sub_eq_add_neg]

end QINilpotent.PaperI.Detection
