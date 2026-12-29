module

public import QINilpotent.PaperI.PathAlgebra.Defects

/-! The pair term in the top reading separates into the leading pairing and lower order terms. -/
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
theorem two_two (V : Piece N (second N) U) (q : H →ₗ[ℝ] Z) (hx : x ∈ N) (hy : y ∈ N) :
    q ⁅tail₂ V x,tail₂ V y⁆ = q ⁅slow₂ V q x,slow₂ V q y⁆ := by
  have he := silent_bracket q (tail_mem V hx) (fast₂ V q y)
  have he' := silent_bracket q (slow₂_mem V q hy) (fast₂ V q x)
  rw [lie_sub,map_sub,sub_eq_zero] at he
  rw [lie_sub,map_sub,sub_eq_zero] at he'
  rw [he,← lie_skew (tail₂ V x),← lie_skew (slow₂ V q x),map_neg,map_neg,he']

theorem Fast.mixed (x : H) (hy : y ∈ N) :
    q ⁅head₁ V x,tail₂ V y⁆ =
      pairing V T q (V.p x) (read₂ V T y) + q ⁅slow₁ V C x,slow₃ V T q y⁆ := by
  conv_lhs => rw [← read_tail V T y,lie_add,map_add]
  rw [h.remove₄ (head_mem V _) (rest_mem V T hy) (slow₁_mem V C _) (fast_head V C x)
    (fast₃ V T q y)]
  rfl

theorem Fast.top_bracket (hx : x ∈ N) (hy : y ∈ N) :
    q ⁅x,y⁆ =
      (pairing V T q (V.p x) (read₂ V T y) - pairing V T q (V.p y) (read₂ V T x)) +
      (q ⁅head₁ V x,head₁ V y⁆ + q ⁅slow₂ V q x,slow₂ V q y⁆ +
        q ⁅slow₁ V C x,slow₃ V T q y⁆ - q ⁅slow₁ V C y,slow₃ V T q x⁆) := by
  conv_lhs => rw [← head_tail V x,← head_tail V y]
  rw [add_lie,lie_add,lie_add,← lie_skew (tail₂ V x) (head₁ V y),map_add,map_add,map_add,map_neg,
    two_two V q hx hy,h.mixed T _ hy,h.mixed T _ hx]
  abel

theorem Fast.top_four (hx : x ∈ N) (hy : y ∈ N) (ha : a ∈ N) (hb : b ∈ N) :
    q ⁅x,⁅y,⁅a,b⁆⁆⁆ =
    q ⁅slow₁ V C x,⁅slow₁ V C y,⁅slow₁ V C a,slow₁ V C b⁆⁆⁆ :=
  h.remove₄ hx (lie_mem_lie hy (lie_mem_lie ha hb)) (slow₁_mem V C _) (fast₁ V C x)
    (h.drop₃ hy ha hb)

end QINilpotent.PaperI.Detection
