module

public import QINilpotent.PaperI.EstimateRockland.Powers
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Putting a finite homogeneous system of mixed orders into one positive
operator. The product of the orders is a convenient common multiple. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {ι κ : Type*} [Fintype κ] {a : ι → ℕ}

structure System (a : ι → ℕ) (κ : Type*) where
  row : κ → Operator ι
  order : κ → ℕ
  positive : ∀ j, 0 < order j
  homogeneous : ∀ j, Weighted a (order j) (row j)

namespace System
variable (S : System a κ)

def multiple := ∏ j, S.order j
def orderAll := 2 * S.multiple + 2 * S.multiple
def exponent (j : κ) := S.multiple / S.order j

theorem multiple_pos : 0 < S.multiple := Finset.prod_pos fun i _ => S.positive i

theorem order_pos : 0 < S.orderAll := by
  have := S.multiple_pos
  unfold orderAll
  exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos 1) this) _

theorem divides (j : κ) : S.order j ∣ S.multiple :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ _)

theorem exponent_pos (j : κ) : 0 < S.exponent j :=
  Nat.div_pos (Nat.le_of_dvd S.multiple_pos (S.divides j)) (S.positive j)

noncomputable def piece (j : κ) := (adj (S.row j) * S.row j)^S.exponent j

noncomputable def combined : Operator ι := ∑ j, adj (S.piece j) * S.piece j

theorem piece_weight (j : κ) : Weighted a (2 * S.multiple) (S.piece j) := by
  have h := ((S.homogeneous j).star.mul (S.homogeneous j)).pow (S.exponent j)
  rw [← two_mul,mul_assoc,exponent,Nat.mul_div_cancel' (S.divides j)] at h
  exact h

theorem weight : Weighted a S.orderAll S.combined :=
  Weighted.sum _ fun j _ => (S.piece_weight j).star.mul (S.piece_weight j)

theorem self : adj S.combined = S.combined := by
  unfold combined
  simp only [map_sum,adj_mul,adj_adj]

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
    {B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {X : ι → End ℝ M} (h : Skew B X)
include h

theorem expand (x : M) : B (lift ℝ X S.combined x) x =
    ∑ j, B (lift ℝ X (S.piece j) x) (lift ℝ X (S.piece j) x) := by
  unfold combined
  rw [map_sum,LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => h.pairing _ _ _

theorem nonnegative (x : M) : 0 ≤ B (lift ℝ X S.combined x) x := by
  rw [S.expand h]
  exact Finset.sum_nonneg fun _ _ => h.pos _

theorem kernel (definite : ∀ x, B x x = 0 → x = 0)
    {x : M} (eq : lift ℝ X S.combined x = 0) (j : κ) : lift ℝ X (S.row j) x = 0 := by
  have hz := (S.expand h x).symm
  rw [eq,map_zero,LinearMap.zero_apply] at hz
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => h.pos _)).mp hz j (Finset.mem_univ _)
  exact h.square_power definite _ (S.exponent_pos j) (definite _ t)

end System
end Operator

end QINilpotent.PaperI.Estimates
