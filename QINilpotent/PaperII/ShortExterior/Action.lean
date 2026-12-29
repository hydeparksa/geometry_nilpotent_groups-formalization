module

public import QINilpotent.PaperII.ShortExterior.Insertion

/-! The action on the values and the action in the slots enter the boundary with coefficients one and one half respectively. The raising operators reverse brackets. -/
@[expose] public section
namespace QINilpotent.PaperII.Short.Exterior
open Module Koszul
open scoped RealInnerProductSpace
variable {U W I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [AddCommGroup W] [Module ℝ W] [Fintype I] {n k : ℕ}
    {X R : U →ₗ[ℝ] Module.End ℝ W} {b : OrthonormalBasis I ℝ U}
    {C : U →ₗ[ℝ] Module.End ℝ U} {A B : Module.End ℝ U}


structure Compatible (R : U →ₗ[ℝ] Module.End ℝ W) (C : U →ₗ[ℝ] Module.End ℝ U) : Prop where
  skew : ∀ x y, C x y = - C y x
  jacobi : ∀ x y z, C x (C y z) - C y (C x z) = C (C x y) z
  reverse : ∀ x y z, R x (R y z) - R y (R x z) = -R (C x y) z

variable (R C) in
noncomputable def symbol (s : ℝ) :
    Alt U W k →ₗ[ℝ] (U →ₗ[ℝ] Alt U W k) where
  toFun f := {
    toFun x := (R x).compAlternatingMap f + s • slots (C x) f
    map_add' x y := by
      ext v
      simp only [map_add,LinearMap.add_apply,add_apply,slots_add,smul_add,LinearMap.compAlternatingMap_apply]
      abel
    map_smul' t x := by
      ext v
      simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,smul_apply,slots_smul,add_apply,
        LinearMap.compAlternatingMap_apply]
      rw [smul_add,smul_comm]
  }
  map_add' f g := by
    ext x v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,slots_apply,add_apply,
      LinearMap.compAlternatingMap_apply,map_add,Finset.sum_add_distrib,smul_apply,smul_add]
    abel
  map_smul' t f := by
    ext x v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,RingHom.id_apply,smul_apply,add_apply,map_smul,
      slots_apply,LinearMap.compAlternatingMap_apply,← Finset.smul_sum]
    rw [smul_add,smul_comm]

theorem symbol_apply (s : ℝ) (x : U) (f : Alt U W k) (v : Fin k → U) :
    symbol R C s f x v = R x (f v) + s • ∑ j, f (Function.update v j (C x (v j))) := by
  rw [← slots_apply]
  rfl

theorem insert_symbol (s : ℝ) (x y : U) (f : Alt U W (k+1)) :
    insert x (symbol R C s f y) = symbol R C s (insert x f) y + s • insert (C y x) f := by
  change insert x ((R y).compAlternatingMap f + s • slots (C y) f) =
    (R y).compAlternatingMap (insert x f) + s • slots (C y) (insert x f) + _
  rw [map_add,map_smul,insert_slots,smul_add,add_comm (s • insert _ _),← add_assoc]
  rfl

end QINilpotent.PaperII.Short.Exterior
