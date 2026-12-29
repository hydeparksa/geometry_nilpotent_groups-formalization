module

public import QINilpotent.PaperI.PowerSymbol.Solve
public import QINilpotent.PaperI.PowerReturn.Theorem

/-! The physical exponents interpolate from the ordinary list to the weighted list at the endpoint. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {θ φ : ℝ} {a b s : ℚ}

noncomputable def travel (θ : ℝ) (a : ℚ) := 1 + θ * ((a : ℝ) - 1/2)

noncomputable def cost (θ : ℝ) (s : ℚ) := 1 - θ * (1 - (s : ℝ))

noncomputable def cap (θ : ℝ) := 1 + θ/2

noncomputable def ray (θ : ℝ) (a s : ℚ) := cost θ s / travel θ a

noncomputable def gap (θ : ℝ) (a b s : ℚ) := θ * (2 - (a : ℝ) - (b : ℝ) - (s : ℝ))

theorem travel_half (θ : ℝ) : travel θ (1/2) = 1 := by norm_num [travel]

theorem cost_full (θ : ℝ) : cost θ 1 = 1 := by simp [cost]

theorem travel_one (a : ℚ) : travel 1 a = (a : ℝ) + 1/2 := by unfold travel; ring

theorem cost_one (s : ℚ) : cost 1 s = (s : ℝ) := by simp [cost]

theorem one_le_travel (hθ : 0 ≤ θ) (ha : 1/2 ≤ a) : 1 ≤ travel θ a := by
  have H : ((1/2 : ℚ):ℝ) ≤ (a:ℝ) := Rat.cast_le.mpr ha
  norm_num at H
  exact le_add_of_nonneg_right (mul_nonneg hθ (sub_nonneg.mpr H))

theorem travel_le (hθ : 0 ≤ θ) (ha : a ≤ 1) : travel θ a ≤ cap θ := by
  have H : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  unfold travel cap
  nlinarith

theorem cost_le (hθ : 0 ≤ θ) (hs : s ≤ 1) : cost θ s ≤ 1 := by
  have H : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  exact sub_le_self _ (mul_nonneg hθ (sub_nonneg.mpr H))

theorem cost_lower (hθ : θ ∈ Icc (0:ℝ) 1) (hs : 1/2 ≤ s) : 1/2 ≤ cost θ s := by
  have H : ((1/2 : ℚ):ℝ) ≤ (s:ℝ) := Rat.cast_le.mpr hs
  norm_num at H
  unfold cost
  nlinarith [hθ.1,hθ.2]

theorem gap_pos (hθ : 0 < θ) (h : a+s+b < 2) : 0 < gap θ a b s := by
  have E : (a:ℝ) + (s:ℝ) + (b:ℝ) < 2 := by exact_mod_cast h
  exact mul_pos hθ (by linarith)

theorem gap_identity (θ : ℝ) (a b s : ℚ) :
    gap θ a b s + cost θ s = 3 - travel θ a - travel θ b := by
  unfold gap travel cost
  ring

end QINilpotent.PaperI.Powers
