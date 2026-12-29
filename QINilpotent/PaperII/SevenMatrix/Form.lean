module

public import QINilpotent.PaperII.SevenModule.Action

/-! The eighth line has square minus one, and the original form is multiplied by six. This choice cancels the required quadratic bracket over the reals. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev S := ℝ × U

noncomputable def wide : LinearMap.BilinForm ℝ S where
  toFun x :=
    { toFun := fun y => -x.1*y.1 + 6*b x.2 y.2
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  map_add' := by intros; apply LinearMap.ext; intro z; simp; ring
  map_smul' := by intros; apply LinearMap.ext; intro z; simp; ring

abbrev W := ↥(skewAdjointLieSubalgebra wide)

theorem wide_apply (x y : S) : wide x y = -x.1*y.1 + 6*b x.2 y.2 := rfl

theorem mem (A : End ℝ S) : A ∈ skewAdjointLieSubalgebra wide ↔
    ∀ x y, wide (A x) y = -wide x (A y) := by
  change A ∈ wide.skewAdjointSubmodule ↔ _
  rw [LinearMap.mem_skewAdjointSubmodule]
  change (∀ x y, wide (A x) y = wide x (-(A y))) ↔ _
  simp only [map_neg]

theorem skew (A : W) : ∀ x y, wide (A.val x) y = -wide x (A.val y) :=
  (mem _).mp A.property

noncomputable def raw (u : U) : End ℝ S where
  toFun x := (6*b u x.2,x.1 • u + cross u x.2)
  map_add' x y := by
    apply Prod.ext
    · simp [mul_add]
    simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]
    abel
  map_smul' t x := by
    apply Prod.ext
    · simp; ring
    simp [smul_add,mul_smul]

theorem raw_apply (u : U) (x : S) : raw u x = (6*b u x.2,x.1 • u + cross u x.2) := rfl

end QINilpotent.PaperII.Seven
