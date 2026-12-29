module

public import QINilpotent.PaperI.EstimateTime.Letters

/-! Testing the heat row against a smooth vector kills every spatial
letter first. The same row then kills the time letter, when present. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


namespace Heat
open Operator
open FreeAlgebra (lift lift_ι_apply)
variable {ι : Type*}
namespace Letters
variable (T : Letters ι) {M : Type*} [AddCommGroup M] [Module ℝ M]
    {B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {X : ι → End ℝ M}
    (h : Skew B X) (definite : ∀ x, B x x = 0 → x = 0)

include h

theorem heat_pair (x : M) :
    B (lift ℝ X T.heat x) x = -∑ j ∈ T.space, B (X j x) (X j x) := by
  have t : B (lift ℝ X (temporalOp T.clock) x) x = 0 := by
    cases T.clock with
    | none => rw [temporalOp,map_zero,LinearMap.zero_apply,map_zero,LinearMap.zero_apply]
    | some j => rw [temporalOp,lift_ι_apply,h.diagonal]
  unfold heat laplace
  rw [map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,t,zero_add,
    map_sum,LinearMap.sum_apply,map_sum,LinearMap.sum_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_pow,lift_ι_apply,pow_two,mul_apply_eq_comp,h.anti]

include definite

theorem space_kernel {x : M} (eq : lift ℝ X T.heat x = 0) (j : ι) (hj : j ∈ T.space) :
    X j x = 0 := by
  have t := T.heat_pair h x
  rw [eq,map_zero,LinearMap.zero_apply,eq_comm,neg_eq_zero] at t
  exact definite _ ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => h.pos _)).mp t j hj)

theorem time_kernel {x : M} (eq : lift ℝ X T.heat x = 0) (j : ι)
    (hj : T.clock = some j) : X j x = 0 := by
  have z : lift ℝ X T.laplace x = 0 := by
    rw [laplace,map_sum,LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    rw [map_pow,lift_ι_apply,pow_two,mul_apply_eq_comp,T.space_kernel h definite eq k hk,map_zero]
  rwa [heat,hj,temporalOp,map_add,LinearMap.add_apply,z,add_zero,lift_ι_apply] at eq

theorem joint_kernel [Fintype (Option T.Other)] (p : T.Other → ℕ) (hp : ∀ j, 0 < p j)
    {x : M} (eq : lift ℝ X (T.system p hp).combined x = 0) : ∀ j, X j x = 0 := by
  have k := (T.system p hp).kernel h definite eq
  have t : lift ℝ X T.heat x = 0 := k none
  intro j
  by_cases hs : j ∈ T.space
  · exact T.space_kernel h definite t j hs
  by_cases ht : T.clock = some j
  · exact T.time_kernel h definite t j ht
  let r : T.Other := ⟨j,hs,ht⟩
  apply h.pure definite j (hp r)
  have f : lift ℝ X ((FreeAlgebra.ι ℝ j)^p r) x = 0 := k (some r)
  rwa [map_pow,lift_ι_apply] at f

end Letters
end Heat

end QINilpotent.PaperI.Estimates
