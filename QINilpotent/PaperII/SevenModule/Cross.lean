module

public import QINilpotent.PaperII.SevenModule.Generate
public import QINilpotent.PaperII.SevenModule.Form

/-! An integral cross product for the short G₂ module. The coordinates follow the chain of lowering steps. -/
@[expose] public section
namespace QINilpotent.PaperII.Seven
open Module Set
open Images
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra



noncomputable def product (x y : U) : U :=
  let x₀ := x.1
  let x₁ := x.2.1
  let x₂ := x.2.2.1
  let x₃ := x.2.2.2.1
  let x₄ := x.2.2.2.2.1
  let x₅ := x.2.2.2.2.2.1
  let x₆ := x.2.2.2.2.2.2
  let y₀ := y.1
  let y₁ := y.2.1
  let y₂ := y.2.2.1
  let y₃ := y.2.2.2.1
  let y₄ := y.2.2.2.2.1
  let y₅ := y.2.2.2.2.2.1
  let y₆ := y.2.2.2.2.2.2
  (2*(-(x₀*y₃-x₃*y₀)+(x₁*y₂-x₂*y₁)),
  2*(-(x₀*y₄-x₄*y₀)+(x₁*y₃-x₃*y₁)),
  2*(-(x₀*y₅-x₅*y₀)+(x₂*y₃-x₃*y₂)),
  -(x₀*y₆-x₆*y₀)-(x₁*y₅-x₅*y₁)+(x₂*y₄-x₄*y₂),
  2*(-(x₁*y₆-x₆*y₁)+(x₃*y₄-x₄*y₃)),
  2*(-(x₂*y₆-x₆*y₂)+(x₃*y₅-x₅*y₃)),
  2*(-(x₃*y₆-x₆*y₃)+(x₄*y₅-x₅*y₄)))

set_option maxHeartbeats 650000 in
noncomputable def cross : U →ₗ[ℝ] End ℝ U where
  toFun x :=
    { toFun := product x
      map_add' := by intros; ext <;> simp [product] <;> ring
      map_smul' := by intros; ext <;> simp [product] <;> ring }
  map_add' := by intros; apply LinearMap.ext; intro z; ext <;> simp [product] <;> ring
  map_smul' := by intros; apply LinearMap.ext; intro z; ext <;> simp [product] <;> ring

theorem cross_apply (x y : U) : cross x y = product x y := rfl

theorem cross_skew (x y z : U) : b (cross x y) z = - b y (cross x z) := by
  simp [cross_apply,b,product]
  ring

end QINilpotent.PaperII.Seven
