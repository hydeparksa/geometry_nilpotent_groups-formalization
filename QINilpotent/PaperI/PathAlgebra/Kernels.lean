module

public import QINilpotent.PaperI.IntrinsicTriple.Reduction
public import QINilpotent.PaperI.BCHFour.Product

/-! The third and second components that can still contribute to a prescribed reading after further brackets. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Submodule LieSubmodule

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    (V : Piece N (second N) U) (T : Piece (second N) (third N) W) (q : H →ₗ[ℝ] Z)
    {C : Submodule ℝ U}

def silentThree (N : LieIdeal ℝ H) (q : H →ₗ[ℝ] Z) : Submodule ℝ H where
  carrier := {z | z ∈ third N ∧ ∀ x ∈ N, q ⁅x,z⁆ = 0}
  zero_mem' := ⟨(third N).zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    exact ⟨(third N).add_mem ha hb,fun x hx => by rw [lie_add,map_add,h x hx,k x hx,zero_add]⟩
  smul_mem' := by
    rintro r a ⟨ha,h⟩
    exact ⟨(third N).smul_mem _ ha,fun x hx => by rw [lie_smul,map_smul,h x hx,smul_zero]⟩

def silentTwo (N : LieIdeal ℝ H) (q : H →ₗ[ℝ] Z) : Submodule ℝ H where
  carrier := {w | w ∈ second N ∧ ∀ x ∈ N, ⁅x,w⁆ ∈ silentThree N q}
  zero_mem' := ⟨(second N).zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,k⟩
    exact ⟨(second N).add_mem ha hb,fun x hx => by
      rw [lie_add]
      exact (silentThree N q).add_mem (h x hx) (k x hx)⟩
  smul_mem' := by
    rintro r a ⟨ha,h⟩
    exact ⟨(second N).smul_mem _ ha,fun x hx => by
      rw [lie_smul]
      exact (silentThree N q).smul_mem _ (h x hx)⟩

structure Fast (V : Piece N (second N) U) (q : H →ₗ[ℝ] Z) (C : Submodule ℝ U) : Prop where
  stop : ∀ x ∈ fifth N, q x = 0
  last : ∀ c ∈ N, V.p c ∈ C → ∀ z ∈ third N, q ⁅c,z⁆ = 0
  pair : ∀ c ∈ N, V.p c ∈ C → ∀ y ∈ N, ⁅c,y⁆ ∈ silentTwo N q

end QINilpotent.PaperI.Detection
