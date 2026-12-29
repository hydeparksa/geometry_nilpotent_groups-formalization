module

public import QINilpotent.PaperI.ExamplePacket.Remainder
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Counting the modes above the angular cut. Every positive number of steps occurs, and the count differs from the logarithm by a bounded amount. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace
open Threshold (radius radius_one)

theorem square_radius (i : ℕ) : R i^2 = (16:ℝ)^i := by
  rw [R,← pow_mul,mul_comm,pow_mul]
  norm_num

noncomputable def index (j : ℕ) := log (2*π*radius j) / log 16

noncomputable def count (j : ℕ) := ⌊index j⌋₊ + 1

theorem index_nonneg (j : ℕ) : 0 ≤ index j :=
  div_nonneg (Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by linarith [Real.pi_gt_three]) (radius_one j))) (Real.log_nonneg (by norm_num))

theorem active (j i : ℕ) : R i^2 ≤ 2*π*radius j ↔ i < count j := by
  have hr := zero_lt_one.trans_le (radius_one j)
  rw [count,Nat.lt_succ_iff,Nat.le_floor_iff (index_nonneg j),index,
    le_div_iff₀ (Real.log_pos (by norm_num)),← Real.log_pow,square_radius,
    Real.log_le_log_iff (by positivity) (by positivity)]

def J (n : ℕ) := 16^(n-1)

theorem large : Tendsto J atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 16)).comp (tendsto_sub_atTop_nat 1)

theorem hit : ∀ᶠ n in atTop, count (J n) = n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm]
  have hr : radius (J (k+1)) = (16:ℝ)^k := by
    have hu := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 16) (n := k)
    simpa [radius,J] using max_eq_right hu
  have hl : k < count (J (k+1)) := by
    rw [← active,hr,square_radius]
    exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
  have hh : ¬k+1 < count (J (k+1)) := by
    rw [← active,hr,square_radius,pow_succ,mul_comm]
    exact (mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_four]) (by positivity)).not_ge
  omega

theorem count_log (j : ℕ) (hj : 1 ≤ j) :
    |(count j:ℝ) - log j / log 16| ≤ 2 := by
  have h₁ := Nat.floor_le (index_nonneg j)
  have h₂ := Nat.lt_floor_add_one (index j)
  have hr : radius j = (j:ℝ) := max_eq_right (by exact_mod_cast hj)
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  have h : index j = log (2*π)/log 16 + log j/log 16 := by
    rw [index,hr,Real.log_mul (by positivity) hp.ne',add_div]
  have lo : 0 ≤ log (2*π)/log 16 :=
    div_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])) (Real.log_nonneg (by norm_num))
  have hi : log (2*π)/log 16 ≤ 1 :=
    (div_le_one (Real.log_pos (by norm_num))).mpr
      (Real.log_le_log (by positivity) (by linarith [Real.pi_lt_four]))
  rw [count,Nat.cast_add,Nat.cast_one,abs_le]
  constructor <;> linarith

end QINilpotent.PaperI.Examples.Pulse
