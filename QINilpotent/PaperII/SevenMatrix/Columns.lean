module

public import QINilpotent.PaperII.SevenMatrix.Split

/-! Only three matrices are needed to check the quadratic relations and the obstruction to nilpotence. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



theorem first (x : S) : (T top).val x =
    (6*x.2.2.2.2.2.2.2,x.1-2*x.2.2.2.2.1,-2*x.2.2.2.2.2.1,-2*x.2.2.2.2.2.2.1,-x.2.2.2.2.2.2.2,0,0,0) := by
  ext <;> simp [T_apply,top,b,cross_apply,product]; ring

theorem next (x : S) : (T (F false top)).val x =
    (-6*x.2.2.2.2.2.2.1,2*x.2.2.2.1,x.1+2*x.2.2.2.2.1,0,-x.2.2.2.2.2.2.1,-2*x.2.2.2.2.2.2.2,0,0) := by
  ext <;> simp [T_apply,F,top,b,cross_apply,product]

theorem zero_weight (x : S) : (T centre).val x =
    (-12*x.2.2.2.2.1,2*x.2.1,-2*x.2.2.1,-2*x.2.2.2.1,x.1,2*x.2.2.2.2.2.1,2*x.2.2.2.2.2.2.1,-2*x.2.2.2.2.2.2.2) := by
  ext <;> simp [T_apply,centre,b,cross_apply,product]; ring

theorem simple (i : Bool) : ⁅T top,T (F i top)⁆ = 0 := by
  cases i
  · apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (⁅T top,T (F false top)⁆ : W).val x = 0
    rw [lie_apply,next,first,next,first]
    ext <;> simp <;> ring
  rw [show F true top = 0 by ext <;> simp [F,top],map_zero,lie_zero]

end QINilpotent.PaperII.Seven
