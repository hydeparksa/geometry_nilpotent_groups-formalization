module

public import QINilpotent.PaperI.ListLevel.Powers
public import Mathlib.MeasureTheory.Integral.Layercake

/-! Weighted integration of level sets. No joint pointwise action is used. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

variable [IsProbabilityMeasure μ]

theorem square_slice (hX : HasMoments μ X) (hH : HasMoments μ H)
    (nn : ∀ ω, 0 ≤ H ω) :
    ENNReal.ofReal (∫ ω, X ω ^ 2 * H ω ∂μ) =
      ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (∫ ω in {ω | t < H ω}, X ω ^ 2 ∂μ) := by
  let W (ω : Ω) := ENNReal.ofReal (X ω ^ 2)
  have m : AEMeasurable W μ := hX.sq.meas.aemeasurable.ennreal_ofReal
  have pos : 0 ≤ᵐ[μ.withDensity W] H := Eventually.of_forall nn
  rw [ofReal_integral_eq_lintegral_ofReal (hX.sq.mul hH).integrable
      (Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _) (nn ω))]
  calc
    _ = ∫⁻ ω, ENNReal.ofReal (H ω) ∂μ.withDensity W := by
      rw [lintegral_withDensity_eq_lintegral_mul₀ m hH.meas.aemeasurable.ennreal_ofReal]
      simp only [W,Pi.mul_apply,ENNReal.ofReal_mul (sq_nonneg _)]
    _ = _ := by
      rw [lintegral_eq_lintegral_meas_lt _ pos (hH.meas.aemeasurable.mono_ac
        (withDensity_absolutelyContinuous _ _))]
      apply lintegral_congr
      intro t
      rw [withDensity_apply',ofReal_integral_eq_lintegral_ofReal hX.sq.integrable.integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _)]

theorem square_compare (hX : HasMoments μ X) (hY : HasMoments μ Y) (hH : HasMoments μ H)
    (hZ : HasMoments μ Z) (nn : ∀ ω, 0 ≤ H ω) (nz : ∀ ω, 0 ≤ Z ω)
    (ha : 0 < a) (hc : 0 ≤ C)
    (bound : ∀ t : ℝ, 0 ≤ t →
      (∫ ω in {ω | t < H ω}, X ω ^ 2 ∂μ) ≤ C * ∫ ω in {ω | t < Z ω}, Y ω ^ 2 ∂μ) :
    (∫ ω, X ω ^ 2 * H ω ^ a ∂μ) ≤ C * ∫ ω, Y ω ^ 2 * Z ω ^ a ∂μ := by
  have pos (ω : Ω) := Real.rpow_nonneg (nn ω) a
  have pos' (ω : Ω) := Real.rpow_nonneg (nz ω) a
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc
    (integral_nonneg (fun ω => mul_nonneg (sq_nonneg _) (pos' ω)))),
    ENNReal.ofReal_mul hc,square_slice hX (hH.rpow ha nn) pos,
    square_slice hY (hZ.rpow ha nz) pos',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have t0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have eq (x : ℝ) (hx : 0 ≤ x) : t < x ^ a ↔ t ^ a⁻¹ < x := by
    rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg t0 a⁻¹) hx ha,
      Real.rpow_inv_rpow t0 ha.ne']
  simp_rw [fun ω => eq _ (nn ω),fun ω => eq _ (nz ω),← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (bound _ (Real.rpow_nonneg t0 _))

end QINilpotent.PaperI.Transfer
