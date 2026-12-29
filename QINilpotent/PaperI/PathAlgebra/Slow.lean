module

public import QINilpotent.PaperI.PathAlgebra.Coordinates

/-! The discarded parts lie in the prescribed subspaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
    {C : Submodule ℝ U}
    {x y a b c : H}

theorem slow₁_mem (C : Submodule ℝ U) (x : H) : slow₁ V C x ∈ N := V.mem _

theorem fast₁ (C : Submodule ℝ U) (x : H) : V.p (x - slow₁ V C x) ∈ C := by
  rw [map_sub,slow₁,LinearMap.comp_apply,V.inv]
  exact inside C _

theorem fast_head (C : Submodule ℝ U) (x : H) : V.p (head₁ V x - slow₁ V C x) ∈ C := by
  rw [map_sub,head₁,LinearMap.comp_apply,V.inv,slow₁,LinearMap.comp_apply,V.inv]
  exact inside C _

theorem fast₂ (x : H) : tail₂ V x - slow₂ V q x ∈ silentTwo N q :=
  inside _ _

theorem fast₃ (x : H) : tail₃ V T x - slow₃ V T q x ∈ silentThree N q :=
  inside _ _

theorem slow₂_mem (hx : x ∈ N) : slow₂ V q x ∈ second N := by
  simpa only [sub_sub_cancel] using!
    (second N).sub_mem (tail_mem V hx) (fast₂ V q x).1

theorem slow₃_mem (hx : x ∈ N) : slow₃ V T q x ∈ third N := by
  simpa only [sub_sub_cancel] using!
    (third N).sub_mem (rest_mem V T hx) (fast₃ V T q x).1

theorem read₂_kill (hx : x ∈ third N) : read₂ V T x = 0 := by
  rw [read₂,LinearMap.comp_apply,tail_fixed V (third_le N hx),T.kill _ hx]

theorem slow₂_kill (hx : x ∈ silentTwo N q) : slow₂ V q x = 0 := by
  rw [slow₂,LinearMap.comp_apply,tail_fixed V hx.1,outside_kill hx]

theorem slow₃_kill (hx : x ∈ silentThree N q) : slow₃ V T q x = 0 := by
  rw [slow₃,LinearMap.comp_apply,rest_fixed V T hx.1,outside_kill hx]

end QINilpotent.PaperI.Detection
