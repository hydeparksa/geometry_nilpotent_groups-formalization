module

public import QINilpotent.PaperI.BoxBalls.Window

/-! The extreme outward change of scale gives radius eight and error at most thirty-two per dyadic step. -/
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

theorem Record.outward (z : Record f M U Q κ σ C n) (b : BoxInterior f U Q ρ)
    (hs : σ ≤ 1) (hj : 0 < j) (hm : j ≤ z.m) :
    BallFit H.horizontal z.u 1 (ρ * 8^j) (pieceBound f * 32^j) := by
  have hp := aspect_pos j
  have h := aspect_ge j
  have g := z.range.grow h (aspect_mono hm)
  have bd := z.prior_estimate hj hm (b := z.shift 1) (r := z.r * (aspectAt j)^4)
    (by rw [z.shift_one]; exact g)
  refine (z.approximation b 1 (by positivity : 0 < (aspectAt j)^4)
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ h) bd).mono ?_ ?_
  · have eq : aspectAt j ^ 4 * (aspectAt j)⁻¹ = 8^j := by
      rw [pow_succ, mul_assoc,mul_inv_cancel₀ hp.ne',mul_one,aspectAt,← pow_mul,
        mul_comm j, pow_mul]
      norm_num
    rw [eq]
  · have le := (Real.rpow_le_rpow_of_exponent_le h hs).trans_eq (Real.rpow_one _)
    refine (mul_le_mul_of_nonneg_left le (mul_nonneg (pieceBound_nonneg f)
      (by positivity : 0 ≤ aspectAt j ^ 4))).trans_eq ?_
    rw [mul_assoc,← pow_succ,aspectAt,← pow_mul,mul_comm j,pow_mul]
    norm_num

end QINilpotent.PaperI.Geometry
