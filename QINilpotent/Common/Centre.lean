module

public import QINilpotent.Common.Barycentre

/-! The intrinsic equation for the centre and its covariance under
left translations and continuous homomorphisms. -/
@[expose] public section
namespace QINilpotent.CentralFiltration
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L] {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    {χ : Y → ℝ} {f : Y → G}

noncomputable def centre (_C : CentralFiltration e c) (μ : Measure Y) (χ : Y → ℝ) (f : Y → G) : G :=
  e.exp (logMean e μ χ (e.exp.symm ∘ f) c)

variable (hχ : Continuous χ) (hs : HasCompactSupport χ) (mass : (∫ y, χ y ∂μ) = 1)
    (hf : Continuous f)
include hχ hs mass hf

theorem centre_iff (z : G) : C.centre μ χ f = z ↔
    (∫ y, χ y • e.exp.symm (z⁻¹ * f y) ∂μ) = 0 := by
  rw [centre,← e.exp.symm.injective.eq_iff,e.exp.symm_apply_apply]
  simpa only [ExpChart.product,e.neg,e.exp.apply_symm_apply,Function.comp_apply] using
    C.logMean_iff μ hχ hs (e.exp.symm.continuous.comp hf) mass (e.exp.symm z)

theorem centre_eq : (∫ y, χ y • e.exp.symm ((C.centre μ χ f)⁻¹ * f y) ∂μ) = 0 :=
  (C.centre_iff μ hχ hs mass hf _).mp rfl

theorem centre_left (g : G) :
    C.centre μ χ (fun y => g * f y) = g * C.centre μ χ f := by
  rw [C.centre_iff μ hχ hs mass (show Continuous (fun y => g * f y) from continuous_const.mul hf)]
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using! C.centre_eq μ hχ hs mass hf

theorem centre_map {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {b : ℕ} (T : CentralFiltration d b)
    (A : G →* H) (hA : Continuous A) :
    T.centre μ χ (A ∘ f) = A (C.centre μ χ f) := by
  rw [T.centre_iff μ hχ hs mass (hA.comp hf)]
  let z := C.centre μ χ f
  have int : Integrable (fun y => χ y • e.exp.symm (z⁻¹ * f y)) μ :=
    (hχ.smul (e.exp.symm.continuous.comp (continuous_const.mul hf))).integrable_of_hasCompactSupport
      hs.smul_right
  have eq := (e.logHom d A hA).integral_comp_comm int
  rw [show (∫ y, χ y • e.exp.symm (z⁻¹ * f y) ∂μ) = 0 from C.centre_eq μ hχ hs mass hf,
    map_zero] at eq
  simp only [map_smul] at eq
  simpa only [e.logHom_apply,e.exp.apply_symm_apply,map_mul,map_inv,
    Function.comp_apply] using! eq

end QINilpotent.CentralFiltration
