module

public import QINilpotent.PaperI.PathAlgebra.Triple

/-! The truncated product and its image under any linear reading killing the fifth term. -/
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

noncomputable def fourthLaw (x y : H) : H :=
  x + y + (1/2 : ℝ) • ⁅x,y⁆ + (1/12 : ℝ) • (⁅x,⁅x,y⁆⁆ - ⁅y,⁅x,y⁆⁆) -
    (1/24 : ℝ) • ⁅y,⁅x,⁅x,y⁆⁆⁆

def ProductAt (N : LieIdeal ℝ H) (x y z : H) := z - fourthLaw x y ∈ fifth N

variable {z : H}

theorem ProductAt.four (h : ProductAt N x y z) (p : H →ₗ[ℝ] Z)
    (hk : ∀ a ∈ fifth N, p a = 0) :
    p z - (p x + p y) =
      (1/2 : ℝ) • p ⁅x,y⁆ + (1/12 : ℝ) • (p ⁅x,⁅x,y⁆⁆ - p ⁅y,⁅x,y⁆⁆) -
      (1/24 : ℝ) • p ⁅y,⁅x,⁅x,y⁆⁆⁆ := by
  have he := hk _ h
  rw [map_sub,sub_eq_zero] at he
  rw [he]
  simp only [fourthLaw,map_sub,map_add,map_smul]
  abel

theorem ProductAt.three (h : ProductAt N x y z) (hx : x ∈ N) (hy : y ∈ N)
    (p : H →ₗ[ℝ] Z) (hk : ∀ a ∈ fourth N, p a = 0) :
    p z - (p x + p y) = (1/2 : ℝ) • p ⁅x,y⁆ + (1/12 : ℝ) • (p ⁅x,⁅x,y⁆⁆ - p ⁅y,⁅x,y⁆⁆) := by
  rw [h.four p (fun _ hu => hk _ (fifth_le N hu)),hk _
    (lie_mem_lie hy (lie_mem_lie hx (lie_mem_lie hx hy))),smul_zero,sub_zero]

theorem ProductAt.two (h : ProductAt N x y z) (hx : x ∈ N) (hy : y ∈ N)
    (p : H →ₗ[ℝ] Z) (hk : ∀ a ∈ third N, p a = 0) :
    p z - (p x + p y) = (1/2 : ℝ) • p ⁅x,y⁆ := by
  rw [h.three hx hy p (fun _ hu => hk _ (fourth_le N hu)),
    hk _ (lie_mem_lie hx (lie_mem_lie hx hy)),hk _ (lie_mem_lie hy (lie_mem_lie hx hy)),
    sub_self,smul_zero,add_zero]

end QINilpotent.PaperI.Detection
