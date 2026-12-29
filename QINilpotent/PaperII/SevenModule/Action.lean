module

public import QINilpotent.PaperII.SevenModule.Cross

/-! Both simple lowering and raising operators act by derivations of the cross product. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



def Preserves (A : End ℝ U) :=
  (∀ x y, b (A x) y = -b x (A y)) ∧ ∀ x y, A (cross x y) = cross (A x) y + cross x (A y)

theorem lower (i : Bool) : Preserves (F i) := by
  refine ⟨skewF i,fun x y => ?_⟩
  cases i <;> ext <;> simp [cross_apply,product,F] <;> ring

theorem upper (i : Bool) : Preserves (E i) := by
  refine ⟨skewE i,fun x y => ?_⟩
  cases i <;> ext <;> simp [cross_apply,product,E] <;> ring

end QINilpotent.PaperII.Seven
