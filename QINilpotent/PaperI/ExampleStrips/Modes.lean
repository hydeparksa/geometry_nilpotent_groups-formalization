module

public import QINilpotent.PaperI.ExampleStrips.Standard

/-! On an angular harmonic the threshold is exactly the ratio of the mode number and the width. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

variable {f : Plane → ℝ} {m : ℝ}

theorem mode (k : ℕ) (h : Strip f) (fourier : ∀ x y t,
    f (x+t,y) + f (x+ -t,y) = 2*cos (m*t) * f (x,y)) :
    Threshold.Frequency.Mode e P.L.S X (P.packet k f) (m/R k) := by
  intro t
  apply Lp.ext
  filter_upwards [P.horizontal k h t,P.horizontal k h (-t),P.packet_ae k h,
    Lp.coeFn_add (P.L.S.T (e.exp (t • X)) (P.packet k f))
      (P.L.S.T (e.exp ((-t) • X)) (P.packet k f)),
    Lp.coeFn_smul (2*cos (m/R k*t)) (P.packet k f)] with ω a b c d f
  rw [d,Pi.add_apply,a,b,f,Pi.smul_apply,c]
  by_cases hk : P.L.k ω = k
  · simp only [read,hk,ite_eq_left,neg_div,fourier,smul_eq_mul]
    rw [show m/R k*t = m*(t/R k) by ring]
  simp [read,hk]

theorem mode_mem {u : Hilbert P.L.μ} (pos : 0 < m)
    (mode : Threshold.Frequency.Mode e P.L.S X u m) :
    u ∈ (P.L.flag.M 1).W := by
  rw [P.L.one_mem]
  intro y hy
  have he := congrArg (inner ℝ y) (mode (π/m))
  rw [inner_add_right,P.L.S.adj,P.L.S.adj,← e.neg,← e.neg,← neg_smul,← neg_smul,hy,hy,
    real_inner_smul_right,mul_div_cancel₀ _ pos.ne',cos_pi] at he
  linarith

theorem on_mode {u : Hilbert P.L.μ} (k j : ℕ) (hm : 0 < m)
    (h : Threshold.Frequency.Mode e P.L.S X u (m/R k)) :
    P.cut j u = if R k ≤ m * Threshold.radius j then u else 0 := by
  have hp := div_pos hm (pos k)
  have he := P.mode_mem hp h
  rw [cut,ContinuousLinearMap.comp_apply,(P.L.flag.M 1).eq he]
  split
  next hz =>
    apply P.L.flag.high P.L.strong j 1 he h
    rw [abs_of_pos hp,div_mul_eq_mul_div,le_div_iff₀ (pos k),one_mul]
    exact hz
  next hz =>
    apply P.L.flag.low P.L.strong j 1 he h
    rw [abs_of_pos hp,div_mul_eq_mul_div,div_lt_iff₀ (pos k),one_mul]
    exact lt_of_not_ge hz

end Pattern

end QINilpotent.PaperI.Examples.Strips
