module

public import QINilpotent.PaperII.SymmetricModel.Layers

/-! The first orthogonal model uses one extra coordinate. Padding acts on the old space and the off-diagonal block is determined by one vector. -/
@[expose] public section
namespace QINilpotent.PaperII.OrthogonalModel
open Module Set LieAlgebra
open Matrix

variable {K I : Type*} [Field K]
    {i j k l : I} {X Y Z : Matrix I I K}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b : I → K} {s : Signs K I}

abbrev Ambient (K I : Type*) := Matrix (Option I) (Option I) K

def pad : Matrix I I K →ₗ[K] Ambient K I where
  toFun X := Matrix.of fun u v => match u,v with
    | some i,some j => X i j
    | _,_ => 0
  map_add' X Y := by ext u v; cases u <;> cases v <;> simp
  map_smul' c X := by ext u v; cases u <;> cases v <;> simp

@[simp] theorem pad_apply (X : Matrix I I K) (i j : I) : pad X (some i) (some j) = X i j := rfl
@[simp] theorem pad_none (X : Matrix I I K) (j) : pad X none j = 0 := by cases j <;> rfl
@[simp] theorem pad_none' (X : Matrix I I K) (i) : pad X i none = 0 := by cases i <;> rfl

theorem pad_injective : Function.Injective (pad (I := I) (K := K)) := by
  intro X Y e
  ext i j
  exact congrArg (fun M => M (some i) (some j)) e

namespace Signs
variable (s)

def block : (I → K) →ₗ[K] Ambient K I where
  toFun a := Matrix.of fun u v => match u,v with
    | some i,none => a i
    | none,some j => -(s.ε j * a j)
    | _,_ => 0
  map_add' a b := by ext u v; cases u <;> cases v <;> simp [mul_add,add_comm]
  map_smul' c a := by ext u v; cases u <;> cases v <;> simp [mul_left_comm]

@[simp] theorem block_col (a : I → K) (i : I) : s.block a (some i) none = a i := rfl
@[simp] theorem block_row (a : I → K) (j : I) : s.block a none (some j) = -(s.ε j * a j) := rfl
@[simp] theorem block_apply (a : I → K) (i j : I) : s.block a (some i) (some j) = 0 := rfl
@[simp] theorem block_none (a : I → K) : s.block a none none = 0 := rfl

theorem block_injective : Function.Injective s.block :=
  fun _ _ e => funext (fun i => congrArg (fun M => M (some i) none) e)

theorem block_ne (h : a ≠ 0) : s.block a ≠ 0 := by
  intro z
  exact h (s.block_injective (z.trans (map_zero s.block).symm))

end Signs

end QINilpotent.PaperII.OrthogonalModel
