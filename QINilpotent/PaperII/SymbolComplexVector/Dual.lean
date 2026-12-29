module

public import QINilpotent.PaperII.SymbolComplexVector.Subspace

/-! Identifying the extended real dual with the dual after complexification. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {E F J : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid J] [Module ℝ J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

noncomputable def dualMap (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    Vec (Dual ℝ E) →ₗ[ℂ] Dual ℂ (Vec E) :=
  extC {
    toFun := co
    map_add' f g := by
      apply base_ext
      intro x
      rw [LinearMap.add_apply,co_inc,co_inc,co_inc,LinearMap.add_apply,Complex.ofReal_add]
    map_smul' t f := by
      apply base_ext
      intro x
      rw [LinearMap.smul_apply,co_inc,co_inc,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
      exact Complex.real_smul.symm }

theorem dualMap_inc (l : Dual ℝ E) : dualMap E (inc l) = co l := extC_inc _ _

theorem dualMap_onto (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    Function.Surjective (dualMap E) := by
  intro l
  exact ⟨inc (Complex.reLm.comp (row l)) + Complex.I • inc (Complex.imLm.comp (row l)),
    by rw [map_add,map_smul,dualMap_inc,dualMap_inc,co_decomp]⟩

theorem dualMap_injective (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    Function.Injective (dualMap E) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x h
  rw [LinearMap.mem_ker] at h
  rw [Submodule.mem_bot]
  have t (u : E) : re x u = 0 ∧ im x u = 0 := by
    have e := LinearMap.congr_fun h (inc u)
    conv_lhs at e => rw [← expansion x,map_add,map_smul,dualMap_inc,dualMap_inc,
      LinearMap.add_apply,LinearMap.smul_apply,co_inc,co_inc,smul_eq_mul]
    exact ⟨by simpa using congrArg Complex.re e,by simpa using congrArg Complex.im e⟩
  apply coordinates
  · rw [map_zero]
    exact LinearMap.ext fun u => (t u).1
  · rw [map_zero]
    exact LinearMap.ext fun u => (t u).2

noncomputable def dualLift (E : Type*) [AddCommMonoid E] [Module ℝ E] :
    Dual ℂ (Vec E) →ₗ[ℂ] Vec (Dual ℝ E) :=
  (LinearEquiv.ofBijective (dualMap E) ⟨dualMap_injective E,dualMap_onto E⟩).symm.toLinearMap

theorem dualLift_co (l : Dual ℝ E) : dualLift E (co l) = inc l := by
  rw [← dualMap_inc]
  exact (LinearEquiv.ofBijective _ _).symm_apply_apply _

end SymbolComplex

end QINilpotent.PaperII
