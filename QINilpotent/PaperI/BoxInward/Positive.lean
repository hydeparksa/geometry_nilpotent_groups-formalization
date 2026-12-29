module

public import QINilpotent.PaperI.BoxInward.Centre

/-! An inward step reduces the guaranteed ordinary radius by sixty-four and the divided error by at least sixteen. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {a h ρ E : ℝ}
variable [Fintype ι]

theorem Record.inward (z : Record f M U Q κ σ C n) (b : BoxInterior f U Q ρ)
    (hs : σ ≤ 1) (hk : κ ≤ 1/5) {x : G} (hx : dist 1 (z.shift x) * z.t ≤ 2*z.R^4)
    (hj : 0 < j) (hm : j ≤ z.m) :
    BallFit H.horizontal z.u x (ρ * (1/64)^j) (pieceBound f * (1/16)^j) := by
  have hp := aspect_pos j
  have h := aspect_ge j
  have g := z.range.shrink hk hj (aspect_mono hm) hx
  have bd := z.prior_estimate hj hm (b := z.shift x) g
  refine (z.approximation b x (by positivity : 0 < ((1:ℝ)/32)^j)
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ h) bd).mono ?_ ?_
  · rw [aspectAt,← inv_pow,← mul_pow]
    norm_num
  · have le := (Real.rpow_le_rpow_of_exponent_le h hs).trans_eq (Real.rpow_one _)
    refine (mul_le_mul_of_nonneg_left le (mul_nonneg (pieceBound_nonneg f)
      (by positivity : 0 ≤ ((1:ℝ)/32)^j))).trans_eq ?_
    rw [mul_assoc,aspectAt,← mul_pow]
    norm_num

end QINilpotent.PaperI.Geometry
