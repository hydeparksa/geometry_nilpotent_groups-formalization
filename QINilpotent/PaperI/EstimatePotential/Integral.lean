module

public import QINilpotent.PaperI.EstimatePotential.Random
public import QINilpotent.PaperI.EstimatePotential.Jet
public import QINilpotent.PaperI.EstimateRapid.Majorant

/-! The absolute integral of a potential against a sufficiently high
inverse power is one Hilbert lattice majorant for the entire Schwartz ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
open Mark
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L)
    {f : L → Hilbert μ} {m b : ℕ} {C : ℝ}

noncomputable def majorant (m : ℕ) (f : L → Hilbert μ) (x : L) : Hilbert μ :=
  ((1+‖x‖)^m)⁻¹ • |f x|

theorem intMajorant [IsAddHaarMeasure ν] (hf : Continuous f) (bound : ∀ x, ‖f x‖ ≤ C * (1+‖x‖)^b) :
    Integrable (majorant (b+ν.integrablePower) f) ν := by
  have ct : Continuous (majorant (b+ν.integrablePower) f) :=
    by
      have hw : Continuous (fun x : L => (1+‖x‖)^(b+ν.integrablePower)) := by fun_prop
      exact (hw.inv₀ (fun x => by dsimp; positivity)).smul (Areas.abs_cont hf)
  refine ((integrable_inverse ν).const_mul C).mono' ct.aestronglyMeasurable (ae_of_all _ ?_)
  intro x
  rw [majorant,norm_smul,norm_abs_eq_norm,Real.norm_eq_abs,abs_of_pos (by positivity)]
  calc
    _ ≤ ((1+‖x‖)^(b+ν.integrablePower))⁻¹ * (C * (1+‖x‖)^b) :=
      mul_le_mul_of_nonneg_left (bound x) (by positivity)
    _ = _ := by
      rw [pow_add]
      field_simp

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem integrand (m : ℕ) (f : L → Hilbert μ) (φ : 𝓢(L, ℝ)) (x : L) :
    |φ x • f x| ≤ normAt m φ • majorant m f x := by
  rw [Transfer.abs_smul_eq,majorant,smul_smul]
  have b : |φ x| ≤ normAt m φ * ((1+‖x‖)^m)⁻¹ := by
    rw [← Real.norm_eq_abs,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
    exact weighted m φ x
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul |φ x| |f x|,Lp.coeFn_smul (normAt m φ * ((1+‖x‖)^m)⁻¹) |f x|,
    Lp.coeFn_abs (f x)] with ω ha hb hc
  rw [ha,hb,Pi.smul_apply,Pi.smul_apply,hc,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right b (abs_nonneg _)

variable (hf : Continuous f) (hi : Integrable (majorant m f) ν)
include hf hi

theorem integrable (φ : 𝓢(L, ℝ)) : Integrable (fun x => φ x • f x) ν :=
  (hi.smul (normAt m φ)).mono (φ.continuous.smul hf).aestronglyMeasurable
    (ae_of_all _ fun x => norm_le_norm_of_abs_le_abs
      ((integrand m f φ x).trans (le_abs_self _)))

noncomputable def pairing : 𝓢(L, ℝ) →ₗ[ℝ] Hilbert μ where
  toFun φ := ∫ x, φ x • f x ∂ν
  map_add' := by
    intro φ ψ
    simp only [add_apply,add_smul]
    exact integral_add (integrable ν hf hi φ) (integrable ν hf hi ψ)
  map_smul' := by
    intro r φ
    simp only [smul_apply,smul_eq_mul, mul_smul,RingHom.id_apply]
    exact integral_smul r _

theorem pairing_bound (φ : 𝓢(L, ℝ)) :
    |pairing ν hf hi φ| ≤ normAt m φ • (∫ x, majorant m f x ∂ν) := by
  rw [← integral_smul]
  exact Areas.abs_integral_ae (integrable ν hf hi φ) (hi.smul (normAt m φ))
    (ae_of_all _ (integrand m f φ))

end Potential

end QINilpotent.PaperI.Estimates
