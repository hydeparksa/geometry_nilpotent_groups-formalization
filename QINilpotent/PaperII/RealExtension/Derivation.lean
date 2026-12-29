module

public import QINilpotent.PaperII.RealExtension.Tensor

/-! The complex-linear extension of a real derivation is again a derivation. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {M : Type*} [LieRing M] [LieAlgebra ℝ M]

theorem real_extension (F : LieDerivation ℝ M M) (x : M) :
    F.toLinearMap.baseChange ℂ (realIn x) = realIn (F x) :=
  F.toLinearMap.baseChange_tmul _ _

omit [LieRing M] [LieAlgebra ℝ M] in
theorem complex_leibniz {W : Type*} [LieRing W] [LieAlgebra ℂ W]
    (j : M → W) (ind : ∀ {p : W → Prop}, (∀ x, p (j x)) →
      (∀ x y, p x → p y → p (x+y)) → (∀ t : ℂ, ∀ x, p x → p (t • x)) → ∀ u, p u)
    (T : End ℂ W) (h : ∀ a b, T ⁅j a,j b⁆ = ⁅j a,T (j b)⁆ - ⁅j b,T (j a)⁆)
    (x : W) : ∀ y, T ⁅x,y⁆ = ⁅x,T y⁆ - ⁅y,T x⁆ := by
    refine ind (p := fun u => ∀ v, T ⁅u,v⁆ = ⁅u,T v⁆ - ⁅v,T u⁆) ?_ ?_ ?_ x
    · intro a v
      refine ind (p := fun w => T ⁅j a,w⁆ = ⁅j a,T w⁆ - ⁅w,T (j a)⁆)
        ?_ ?_ ?_ v
      · intro b
        exact h a b
      · intro b c h g
        rw [lie_add,map_add,h,g,map_add,lie_add,add_lie,add_sub_add_comm]
      intro t b h
      rw [lie_smul,map_smul,h,map_smul,lie_smul,smul_lie,smul_sub]
    · intro a b h g w
      rw [add_lie,map_add,h,g,map_add,add_lie,lie_add,add_sub_add_comm]
    intro t a h w
    rw [smul_lie,map_smul,h,map_smul,smul_lie,lie_smul,smul_sub]

noncomputable def extend (F : LieDerivation ℝ M M) :
    LieDerivation ℂ (Complexified M) (Complexified M) where
  toLinearMap := F.toLinearMap.baseChange ℂ
  leibniz' x y := by
    refine complex_leibniz realIn (fun {_} => complex_induction)
      (F.toLinearMap.baseChange ℂ) ?_ x y
    intro a b
    rw [← realIn.map_lie,real_extension,real_extension,real_extension,F.apply_lie_eq_sub,
      map_sub,realIn.map_lie,realIn.map_lie]

theorem extend_real (F : LieDerivation ℝ M M) (x : M) :
    extend F (realIn x) = realIn (F x) := real_extension F x

end QINilpotent.PaperII.RealLayers
