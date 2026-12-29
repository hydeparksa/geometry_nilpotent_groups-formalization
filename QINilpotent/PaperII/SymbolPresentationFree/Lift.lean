module

public import QINilpotent.PaperII.SymbolPresentationFree.Basic

/-! Using the universal property with a specified bracket on an existing vector space. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

structure ProductLaw (W : Type*) [AddCommGroup W] [Module ℂ W] where
  op : W →ₗ[ℂ] W →ₗ[ℂ] W
  self : ∀ x, op x x = 0
  jacobi : ∀ x y z, op x (op y z) = op (op x y) z + op y (op x z)

namespace ProductLaw
variable (B : ProductLaw W)

theorem universal (f : E →ₗ[ℂ] W) :
    ∃ F : Free E →ₗ[ℂ] W, (∀ x, F (generator E x) = f x) ∧
      ∀ x y, F ⁅x,y⁆ = B.op (F x) (F y) := by
  let _ : LieRing W := {
    bracket := fun x y => B.op x y
    add_lie := fun x y z => by
      change B.op (x+y) z = _
      rw [map_add,LinearMap.add_apply]
    lie_add := fun x y z => map_add (B.op x) y z
    lie_self := B.self
    leibniz_lie := B.jacobi }
  let _ : LieAlgebra ℂ W := { lie_smul := fun t x y => map_smul (B.op x) t y }
  exact ⟨(lift f).toLinearMap,lift_generator f,(lift f).map_lie⟩

noncomputable def extend (f : E →ₗ[ℂ] W) : Free E →ₗ[ℂ] W := (B.universal f).choose

theorem extend_gen (f : E →ₗ[ℂ] W) (x) : B.extend f (generator E x) = f x :=
  (B.universal f).choose_spec.1 x

theorem extend_lie (f : E →ₗ[ℂ] W) (x y) : B.extend f ⁅x,y⁆ = B.op (B.extend f x) (B.extend f y) :=
  (B.universal f).choose_spec.2 x y

theorem unique {f : E →ₗ[ℂ] W} {F : Free E →ₗ[ℂ] W}
    (gen : ∀ x, F (generator E x) = f x)
    (lie : ∀ x y, F ⁅x,y⁆ = B.op (F x) (F y)) : F = B.extend f := by
  apply LinearMap.ext
  intro x
  induction x using free_induction with
  | gen v => rw [gen,B.extend_gen]
  | zero => rw [map_zero,map_zero]
  | add v w p q => rw [map_add,map_add,p,q]
  | mul t v p => rw [map_smul,map_smul,p]
  | bracket v w p q => rw [lie,B.extend_lie,p,q]

end ProductLaw

end SymbolComplex.Presentation

end QINilpotent.PaperII
