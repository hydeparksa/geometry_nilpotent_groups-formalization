module

public import QINilpotent.PaperII.SevenModule.Peak

/-! The invariant symmetric form pairs opposite lines with alternating signs. It has split signature. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



noncomputable def b : LinearMap.BilinForm ℝ U where
  toFun x :=
    { toFun := fun y => x.1*y.2.2.2.2.2.2 - x.2.1*y.2.2.2.2.2.1 +
        x.2.2.1*y.2.2.2.2.1 - 2*x.2.2.2.1*y.2.2.2.1 +
        x.2.2.2.2.1*y.2.2.1 - x.2.2.2.2.2.1*y.2.1 + x.2.2.2.2.2.2*y.1
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  map_add' := by intros; apply LinearMap.ext; intro z; simp; ring
  map_smul' := by intros; apply LinearMap.ext; intro z; simp; ring

theorem symmetric (x y : U) : b x y = b y x := by simp [b]; ring

theorem skewF (i : Bool) (x y : U) : b (F i x) y = -b x (F i y) := by
  cases i <;> simp [F,b] <;> ring

theorem skewE (i : Bool) (x y : U) : b (E i x) y = -b x (E i y) := by
  cases i <;> simp [E,b] <;> ring

theorem central_value : b centre centre = -2 := by norm_num [b,centre]

end QINilpotent.PaperII.Seven
