module

public import QINilpotent.PaperI.BoxInward.Scales

/-! Every positive distance up to the reference radius is bracketed by consecutive radii. The corresponding error is a two-thirds power. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric



theorem inward_power (j : ℕ) :
    (((1:ℝ)/64)^j) ^ (2/3:ℝ) = ((1:ℝ)/16)^j := by
  have p : 0 ≤ (1:ℝ)/64 := by norm_num
  rw [← Real.rpow_natCast_mul p,mul_comm (j:ℝ),Real.rpow_mul_natCast p]
  suffices ((1:ℝ)/64) ^ (2/3:ℝ) = 1/16 by rw [this]
  rw [show (1:ℝ)/64 = (1/4:ℝ)^(3:ℕ) by norm_num,← Real.rpow_natCast_mul (by norm_num)]
  norm_num [show (3:ℝ)*(2/3) = (2:ℕ) by norm_num, Real.rpow_natCast]

theorem inward_radii {ρ d : ℝ} (hd : 0 < d) (hle : d ≤ ρ) :
    ∃ j : ℕ, d ≤ ρ * (1/64)^j ∧ ρ * (1/64)^(j+1) < d := by
  have lim : Tendsto (fun j : ℕ => ρ * ((1:ℝ)/64)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).const_mul ρ
  have ex : ∃ j : ℕ, ρ * (1/64)^j < d := (lim.eventually (gt_mem_nhds hd)).exists
  have h := Nat.find_spec ex
  cases e : Nat.find ex with
  | zero =>
    rw [e,pow_zero,mul_one] at h
    exact (h.not_ge hle).elim
  | succ j =>
    exact ⟨j,le_of_not_gt (Nat.find_min ex (by omega : j < Nat.find ex)),e ▸ h⟩

end QINilpotent.PaperI.Geometry
