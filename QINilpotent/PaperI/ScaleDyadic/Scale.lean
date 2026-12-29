module

public import QINilpotent.PaperI.ScaleDyadic.Contract

/-! Dyadic radii and their reciprocals. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise



noncomputable def radius (n : ℕ) : ℝ := ((2^n : ℕ) : ℝ)

noncomputable def dy (n : ℕ) : ℝ := (radius n)⁻¹

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem dy_pos (n : ℕ) : 0 < dy n := inv_pos.mpr (radius_pos n)

theorem radius_eq (n : ℕ) : radius n = (2 : ℝ)^n := by simp [radius]

theorem radius_step (n : ℕ) : radius (n+1) = radius n + radius n := by
  rw [radius_eq,radius_eq,pow_succ,mul_two]

theorem dy_step (n : ℕ) : dy (n+1) = (1/2) * dy n := by
  rw [dy,dy,radius_eq,radius_eq,pow_succ,mul_inv_rev,one_div]

theorem radius_large : Tendsto radius atTop atTop := by
  simp only [show radius = fun n => (2 : ℝ)^n from funext radius_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

theorem dy_small : Tendsto dy atTop (𝓝 0) := tendsto_inv_atTop_zero.comp radius_large

theorem factor_small (i : ℕ) (hi : 0 < i) : (1/2 : ℝ)^(i+1) ≤ 1/4 :=
  calc
    _ ≤ (1/2 : ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = _ := by norm_num

end QINilpotent.PaperI.Scaling
