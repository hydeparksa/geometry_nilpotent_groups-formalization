module

public import QINilpotent.PaperI.ExampleStrips.Sample

/-! For constant times the coefficients grow as the square root. At the endpoint of the varying family the cubic contribution has a non-zero limit. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Sample
variable {a : ℝ} (U : Sample a)


theorem divergence (h : a < 1/6) : Tendsto (fun j => U.q j X) atTop atBot := by
  have ht := ((tendsto_rpow_atTop (show 0 < 1/2-3*a by linarith)).comp widths_tend).const_mul_atTop
    (half_pos U.positive)
  rw [tendsto_atBot]
  intro b
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop (-b))] with j hj hb
  exact neg_le_neg_iff.mp (hb.trans (U.sandwich hj).1)

theorem no_limit (h : a < 1/6) : ¬∃ x, Tendsto (fun j => U.q j X) atTop (𝓝 x) := by
  rintro ⟨x,hx⟩
  exact not_tendsto_nhds_of_tendsto_atBot (U.divergence h) x hx

theorem none (h : a < 1/6) {φ : ℕ → ℕ} (mono : StrictMono φ) (r : V →ₗ[ℝ] ℝ) :
    ¬ Tendsto (fun n => (U.q (φ n)).toContinuousLinearMap) atTop (𝓝 r.toContinuousLinearMap) :=
  fun hc => not_tendsto_nhds_of_tendsto_atBot ((U.divergence h).comp mono.tendsto_atTop)
    _ (Threshold.Contact.evaluate (q := U.q ∘ φ) hc X)

theorem extended (h : a < 1/6) (r : V →ₗ[ℝ] ℝ) :
    Threshold.Contact.Extended U.q r ↔ ∃ b : ℝ,
      r = Threshold.Contact.shear (b • LinearMap.fst ℝ ℝ ℝ) :=
  Threshold.Contact.extended_iff (U.no_limit h) (by simp [U.qY]) (by simp [U.qZ]) r

theorem sqrt_rate (U : Sample 0) : ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ j : ℕ, 1 ≤ j →
    c * √(j:ℝ) ≤ -(U.q j X) ∧ -(U.q j X) ≤ C * √(j:ℝ) := by
  have hp := U.positive
  refine ⟨U.c/2,4*U.c,half_pos hp,by linarith,fun j hj => ?_⟩
  have h := U.sandwich hj
  rw [mul_zero,sub_zero,← Real.sqrt_eq_rpow] at h
  obtain ⟨l,r⟩ := at_centre j hj
  have hm : √(R (centre j)) ≤ 2 * √(j:ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Real.sq_sqrt (Strips.pos _).le,mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  exact ⟨(mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt l.le) (half_pos hp).le).trans h.1,
    h.2.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq (by ring)))⟩

theorem endpoint (U : Sample (1/6)) : Tendsto (fun j => U.q j X) atTop (𝓝 (-U.c)) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/6)).comp widths_tend).const_mul
    (U.K * U.P.L.C * U.ε^4)
  rw [mul_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop 1] with j hj
  have he := U.estimate j hj
  norm_num at he
  rw [Real.norm_eq_abs,sub_neg_eq_add]
  exact he

end Sample

end QINilpotent.PaperI.Examples.Strips
