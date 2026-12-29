module

public import QINilpotent.PaperI.ExampleStrips.Dyadic

/-! The geometric series on either side of the active width telescope. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (radius radius_one)

theorem ratio (i : ℕ) : 4 * √(R i) ≤ 3 * √(R (i+1)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (pos _).le,Real.sq_sqrt (pos _).le]
  linarith [doubling i,pos i]

theorem low_sum (k : ℕ) : ∑ i ∈ Finset.range k, √(R i) ≤ 3 * √(R k) := by
  refine (Finset.sum_le_sum (g := fun i => 3*√(R (i+1)) - 3*√(R i))
    (fun i _ => by linarith [ratio i])).trans ?_
  rw [Finset.sum_range_sub (fun i => 3*√(R i))]
  exact sub_le_self _ (by positivity)

theorem high_sum (k m : ℕ) :
    ∑ i ∈ Finset.range m, (√(R (k+i)))⁻¹ ≤ 4 * (√(R k))⁻¹ := by
  let f (i : ℕ) := 4 * (√(R (k+i)))⁻¹
  have h (i : ℕ) : (√(R (k+i)))⁻¹ ≤ f i - f (i+1) := by
    unfold f
    rw [← Nat.add_assoc]
    have a := Real.sqrt_pos.mpr (pos (k+i))
    have b := Real.sqrt_pos.mpr (pos (k+i+1))
    field_simp
    linarith [ratio (k+i)]
  refine (Finset.sum_le_sum (g := fun i => f i - f (i+1)) (fun i _ => h i)).trans ?_
  rw [Finset.sum_range_sub' f]
  unfold f
  rw [Nat.add_zero]
  exact sub_le_self _ (by positivity)

noncomputable def weight (j i : ℕ) := min (√(R i)) (2*radius j * (√(R i))⁻¹)

theorem weight_pos (j i : ℕ) : 0 ≤ weight j i :=
  le_min (Real.sqrt_nonneg _) (mul_nonneg (by linarith [radius_one j]) (by positivity))

theorem sum_weight {j k n : ℕ} (hj : radius j ≤ R k) (hn : k ≤ n) :
    ∑ i ∈ Finset.range n, weight j i ≤ 11 * √(R k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Finset.sum_range_add]
  have low : ∑ i ∈ Finset.range k, weight j i ≤ 3 * √(R k) :=
    (Finset.sum_le_sum (fun _ _ => min_le_left _ _)).trans (low_sum k)
  have high : ∑ i ∈ Finset.range m, weight j (k+i) ≤ 8 * √(R k) := by
    refine (Finset.sum_le_sum (g := fun i => 2 * radius j * (√(R (k+i)))⁻¹)
      (fun _ _ => min_le_right _ _)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hj zero_le_two)
      (high_sum k m) (by positivity) (by have := pos k; positivity)).trans ?_
    have h := Real.sqrt_pos.mpr (pos k)
    field_simp
    rw [Real.sq_sqrt (pos _).le]
    linarith
  linarith

end QINilpotent.PaperI.Examples.Strips
