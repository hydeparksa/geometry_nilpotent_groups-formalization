module

public import QINilpotent.PaperI.EstimateRockland.Skew
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A repeated integration-by-parts argument for powers, valid on a
common invariant domain. In particular no spectral theorem is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {M ι : Type*} [AddCommGroup M] [Module ℝ M]
    {B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {X : ι → End ℝ M}

/-- If the kernels of T and T² agree, every positive power has the
same kernel. -/
theorem power_one {T : End ℝ M} (h : ∀ y, T (T y) = 0 → T y = 0)
    {k : ℕ} (hk : 0 < k) {x : M} (eq : (T^k) x = 0) : T x = 0 := by
  cases k with
  | zero => exact (Nat.not_lt_zero _ hk).elim
  | succ k =>
    clear hk
    induction k with
    | zero => simpa only [zero_add,pow_one] using eq
    | succ k ih =>
      apply ih
      rw [pow_succ',mul_apply_eq_comp]
      apply h
      rwa [pow_succ',pow_succ' T k,mul_apply_eq_comp,mul_apply_eq_comp] at eq

namespace Skew
variable (h : Skew B X) (definite : ∀ x, B x x = 0 → x = 0)
include h definite

theorem pure (i : ι) {x : M} {k : ℕ} (hk : 0 < k) (eq : (X i ^ k) x = 0) :
    X i x = 0 := by
  refine power_one ?_ hk eq
  intro y he
  apply definite
  rw [h.anti,he,map_zero,neg_zero]

theorem square_power (P : Operator ι) {x : M} {k : ℕ} (hk : 0 < k)
    (eq : lift ℝ X ((adj P * P)^k) x = 0) : lift ℝ X P x = 0 := by
  rw [map_pow] at eq
  have he : lift ℝ X (adj P * P) x = 0 := by
    refine power_one ?_ hk eq
    intro y hy
    apply definite
    rw [h.adjoint (adj P * P),adj_mul,adj_adj,hy,map_zero]
  apply definite
  rw [← h.pairing,he,map_zero,LinearMap.zero_apply]

end Skew
end Operator

end QINilpotent.PaperI.Estimates
