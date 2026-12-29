module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic

/-! A scalar functional acts canonically on families with values in
a finite-dimensional space. This construction is used for limits in
Paper I and for distributional estimates in Paper II. -/
@[expose] public section
namespace QINilpotent
open Module

variable {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (F : (ι → ℝ) →ₗ[ℝ] ℝ)

noncomputable def vectorFunctional : (ι → V) →ₗ[ℝ] V where
  toFun u := (evalEquiv ℝ V).symm {
    toFun := fun f => F (fun j => f (u j))
    map_add' := fun f g => F.map_add (fun j => f (u j)) (fun j => g (u j))
    map_smul' := fun r f => F.map_smul r (fun j => f (u j)) }
  map_add' := by
    intro u v
    rw [← map_add]
    apply congrArg
    apply LinearMap.ext
    intro f
    change F (fun j => f (u j + v j)) = F (fun j => f (u j)) + F (fun j => f (v j))
    simp only [map_add]
    exact F.map_add _ _
  map_smul' := by
    intro r u
    rw [RingHom.id_apply,← map_smul]
    apply congrArg
    apply LinearMap.ext
    intro f
    change F (fun j => f (r • u j)) = r • F (fun j => f (u j))
    simp only [map_smul]
    exact F.map_smul _ _

theorem vectorFunctional_eval (u : ι → V) (f : V →ₗ[ℝ] ℝ) :
    f (vectorFunctional F u) = F (fun j => f (u j)) := by
  simp only [vectorFunctional,LinearMap.coe_mk,AddHom.coe_mk,apply_evalEquiv_symm_apply]

theorem vectorFunctional_map (u : ι → V) (d : V →ₗ[ℝ] W) :
    d (vectorFunctional F u) = vectorFunctional F (fun j => d (u j)) := by
  apply (evalEquiv ℝ W).injective
  apply LinearMap.ext
  intro f
  change (f.comp d) (vectorFunctional F u) = f (vectorFunctional F _)
  rw [vectorFunctional_eval,vectorFunctional_eval]
  rfl

end QINilpotent
