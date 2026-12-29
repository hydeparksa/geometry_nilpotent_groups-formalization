module

public import QINilpotent.PaperI.PowerCosts.Linear

/-! The initial step and the continuation have different coordinates. Both use a finite expansion modulo the common kernel and only the active tensor entries. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {U Z ι α : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {t : Triple U Z} {x : ι → U} {a : ι → ℝ} [Fintype α]

structure Expansion (t : Triple U Z) (x : ι → U) (a : ι → ℝ) (α : Type*) [Fintype α] where
  vector : α → U
  read : α → Dual ℝ U
  price : α → ℝ
  recover : ∀ y, y - ∑ k, read k y • vector k ∈ t.common
  length : ∀ k j, price k + a j < 3
  area : ∀ k n j, t.T (vector k) (vector n) (x j) ≠ 0 → price k + price n < 3 - a j
  cubic : ∀ k n r, t.T (vector k) (vector n) (vector r) ≠ 0 → price k + price n + price r < 3

namespace Expansion
variable (A : Expansion t x a α)

noncomputable def rebuild (y : U) := ∑ k, A.read k y • A.vector k

theorem first (y v w : U) : t.T (A.rebuild y) v w = t.T y v w := by
  have h := t.mem_first.mp (t.common_le_first (A.recover y)) v w
  rw [map_sub,LinearMap.sub_apply,LinearMap.sub_apply] at h
  exact (sub_eq_zero.mp h).symm

theorem second (y v w : U) : t.T y (A.rebuild v) w = t.T y v w := by
  have h := t.middle_zero (A.recover v) y w
  rw [map_sub,LinearMap.sub_apply] at h
  exact (sub_eq_zero.mp h).symm

theorem third (y v w : U) : t.T y v (A.rebuild w) = t.T y v w := by
  have h := t.mem_common.mp (A.recover w) y v
  rw [map_sub] at h
  exact (sub_eq_zero.mp h).symm

theorem pair_formula (l : Dual ℝ Z) (y v w : U) :
    (∑ k, ∑ n, l (t.T (A.vector k) (A.vector n) w) * (A.read k y * A.read n v)) =
      l (t.T y v w) := by
  rw [← A.first y,← A.second _ v]
  simp only [rebuild,_root_.map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem cubic_formula (l : Dual ℝ Z) (y v w : U) :
    (∑ k, ∑ n, ∑ r, l (t.T (A.vector k) (A.vector n) (A.vector r)) *
      (A.read k y * (A.read n v * A.read r w))) = l (t.T y v w) := by
  rw [← A.third _ _ w,← A.pair_formula]
  simp only [rebuild,_root_.map_sum,map_smul,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end Expansion

end QINilpotent.PaperI.Powers
