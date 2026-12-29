module

public import QINilpotent.PaperI.ListLevel.Slice

/-! Hölder's inequality at the two complementary exponents in the square estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

theorem power_add_two {x : ℝ} (hx : 0 ≤ x) (ha : 2 < a) :
    x ^ 2 * x ^ (a - 2) = x ^ a := by
  rw [← Real.rpow_two,← Real.rpow_add' hx (by linarith : (2 : ℝ) + (a - 2) ≠ 0)]
  ring_nf

theorem scalar_holder (hX : HasMoments μ X) (hZ : HasMoments μ Z)
    (nz : ∀ ω, 0 ≤ Z ω) (hp : 2 < p.toReal) :
    (∫ ω, X ω ^ 2 * Z ω ^ (p.toReal - 2) ∂μ) ≤
      lpNorm X p μ ^ 2 * lpNorm Z p μ ^ (p.toReal - 2) := by
  have hp0 : 0 < p.toReal := by linarith
  have hq : 0 < p.toReal - 2 := by linarith
  have conj : Real.HolderConjugate (p.toReal / 2) (p.toReal / (p.toReal - 2)) := by
    refine ⟨?_,by positivity,by positivity⟩
    rw [inv_div,inv_div,inv_one,← add_div]
    field_simp
    ring
  have A := integral_mul_le_Lp_mul_Lq_of_nonneg conj
    (Eventually.of_forall fun ω => sq_nonneg (X ω) : 0 ≤ᵐ[μ] fun ω => X ω ^ 2)
    (Eventually.of_forall fun ω => Real.rpow_nonneg (nz ω) (p.toReal - 2) :
      0 ≤ᵐ[μ] fun ω => Z ω ^ (p.toReal - 2))
    (hX.sq _ ENNReal.ofReal_ne_top) (hZ.rpow hq nz _ ENNReal.ofReal_ne_top)
  apply A.trans
  have e (ω : Ω) : (X ω ^ 2) ^ (p.toReal / 2) = |X ω| ^ p.toReal := by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  have d (ω : Ω) : (Z ω ^ (p.toReal - 2)) ^ (p.toReal / (p.toReal - 2)) =
      Z ω ^ p.toReal := by
    rw [← Real.rpow_mul (nz _),mul_div_cancel₀ _ hq.ne']
  simp_rw [e,d]
  rw [← lp_to_integral hX.abs (fun _ => abs_nonneg _) hp0,
    ← lp_to_integral hZ nz hp0,
    show lpNorm (fun ω => |X ω|) p μ = lpNorm X p μ from lpNorm_abs hX.meas _,
    ← Real.rpow_mul lpNorm_nonneg,← Real.rpow_mul lpNorm_nonneg,
    show p.toReal * (1 / (p.toReal / 2)) = 2 by field_simp,
    show p.toReal * (1 / (p.toReal / (p.toReal - 2))) = p.toReal - 2 by field_simp,
    Real.rpow_two]

theorem layer_estimate [IsProbabilityMeasure μ] (hH : HasMoments μ H)
    (hX : HasMoments μ X) (hZ : HasMoments μ Z) (nn : ∀ ω, 0 ≤ H ω)
    (nz : ∀ ω, 0 ≤ Z ω) (hp : 2 < p.toReal) (hc : 0 ≤ C)
    (bound : ∀ t : ℝ, 0 ≤ t →
      (∫ ω in {ω | t < H ω}, H ω ^ 2 ∂μ) ≤ C * ∫ ω in {ω | t < Z ω}, X ω ^ 2 ∂μ) :
    lpNorm H p μ ^ p.toReal ≤ C * (lpNorm X p μ ^ 2 * lpNorm Z p μ ^ (p.toReal - 2)) := by
  have h := square_compare hH hX hH hZ nn nz (sub_pos.mpr hp) hc bound
  simp_rw [fun ω => power_add_two (nn ω) hp] at h
  rw [lp_to_integral hH nn (by linarith)]
  exact h.trans (mul_le_mul_of_nonneg_left (scalar_holder hX hZ nz hp) hc)

end QINilpotent.PaperI.Transfer
