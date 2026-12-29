module

public import QINilpotent.PaperII.ImagePair.Adjoint
public import Mathlib.Algebra.Lie.SkewAdjoint

/-! Seven real weight lines for the short fundamental weight of G₂. The simple lowering steps have colours 0,1,0,0,1,0. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev U := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

noncomputable def rules : Rules Bool := pairRules 3 1 0

noncomputable def F (j : Bool) : End ℝ U where
  toFun v := bif j then
    (0,0,v.2.1,0,0,v.2.2.2.2.1,0)
  else
    (0,v.1,0,v.2.2.1,2*v.2.2.2.1,0,v.2.2.2.2.2.1)
  map_add' v w := by cases j <;> ext <;> simp; ring
  map_smul' t v := by cases j <;> ext <;> simp; ring

noncomputable def E (j : Bool) : End ℝ U where
  toFun v := bif j then
    (0,v.2.2.1,0,0,v.2.2.2.2.2.1,0,0)
  else
    (v.2.1,0,2*v.2.2.2.1,v.2.2.2.2.1,0,v.2.2.2.2.2.2,0)
  map_add' v w := by cases j <;> ext <;> simp; ring
  map_smul' t v := by cases j <;> ext <;> simp; ring

noncomputable def top : U := (1,0,0,0,0,0,0)
noncomputable def centre : U := (0,0,0,1,0,0,0)

theorem lowering : F false (F true (F false top)) = centre := by
  ext <;> simp [F,top,centre]

theorem killed (j : Bool) : E j top = 0 := by
  cases j <;> ext <;> simp [E,top]

theorem marked (i j : Bool) : neutral F E i j top = rules.mark i j • top := by
  cases i <;> cases j <;> ext <;> simp [neutral_apply,F,E,rules,pairRules,top]

end QINilpotent.PaperII.Seven
