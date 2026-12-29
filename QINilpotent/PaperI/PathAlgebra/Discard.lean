module

public import QINilpotent.PaperI.PathAlgebra.Slow

/-! At each bracket depth the fast parts can be dropped one slot at a time. -/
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

theorem Fast.remove₂ (hx : x ∈ N) (hy : y ∈ N)
    (ha : a ∈ N) (hb : b ∈ N) (hu : V.p (x-a) ∈ C) (hv : V.p (y-b) ∈ C) :
    ⁅x,y⁆ - ⁅a,b⁆ ∈ silentTwo N q := by
  have hh := (silentTwo N q).add_mem (h.pair _ (N.sub_mem hx ha) hu y hy)
    (h.flip (N.sub_mem hy hb) hv ha)
  rwa [sub_lie,lie_sub,sub_add_sub_cancel] at hh

theorem Fast.remove₃ (hx : x ∈ N) (hy : y ∈ second N)
    (ha : a ∈ N) (hu : V.p (x-a) ∈ C) (hv : y-b ∈ silentTwo N q) :
    ⁅x,y⁆ - ⁅a,b⁆ ∈ silentThree N q := by
  have hh := (silentThree N q).add_mem (h.middle (N.sub_mem hx ha) hu hy) (hv.2 a ha)
  rwa [sub_lie,lie_sub,sub_add_sub_cancel] at hh

theorem Fast.remove₄ (hx : x ∈ N) (hy : y ∈ third N)
    (ha : a ∈ N) (hu : V.p (x-a) ∈ C) (hv : y-b ∈ silentThree N q) :
    q ⁅x,y⁆ = q ⁅a,b⁆ := by
  have hh := h.last _ (N.sub_mem hx ha) hu _ hy
  have hk := hv.2 a ha
  rw [sub_lie,map_sub,sub_eq_zero] at hh
  rw [lie_sub,map_sub,sub_eq_zero] at hk
  exact hh.trans hk

theorem Fast.drop₂ (hx : x ∈ N) (hy : y ∈ N) :
    ⁅x,y⁆ - ⁅slow₁ V C x,slow₁ V C y⁆ ∈ silentTwo N q :=
  h.remove₂ hx hy (slow₁_mem V C _) (slow₁_mem V C _) (fast₁ V C x) (fast₁ V C y)

theorem Fast.drop₃ (hx : x ∈ N) (hy : y ∈ N) (ha : a ∈ N) :
    ⁅x,⁅y,a⁆⁆ - ⁅slow₁ V C x,⁅slow₁ V C y,slow₁ V C a⁆⁆ ∈ silentThree N q :=
  h.remove₃ hx (lie_mem_lie hy ha) (slow₁_mem V C _) (fast₁ V C x) (h.drop₂ hy ha)

end QINilpotent.PaperI.Detection
