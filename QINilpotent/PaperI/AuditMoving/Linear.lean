module

public import QINilpotent.PaperI.AuditMoving.Projection

/-! A convergent sequence of linear projections onto a finite-dimensional quotient can be absorbed into near-identity changes of variables. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Perturbation
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Measure Metric
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : ℕ → E →L[ℝ] V} {p : E →L[ℝ] V}

theorem norm_tends (h : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (p x))) :
    Tendsto A atTop (𝓝 p) := by
  let b := finBasis ℝ E
  let e : (E →L[ℝ] V) →ₗ[ℝ] (Fin (finrank ℝ E) → V) :=
    ⟨⟨fun T i => T (b i),fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have he : Function.Injective e := by
    intro R S h
    exact ContinuousLinearMap.ext (LinearMap.congr_fun
      (b.ext (f₁ := R.toLinearMap) (f₂ := S.toLinearMap) fun i => congrFun h i))
  rw [(LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr he)).isEmbedding.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun i => h (b i)

theorem near_identity (onto : Function.Surjective p)
    (h : ∀ x, Tendsto (fun j => A j x) atTop (𝓝 (p x))) :
    ∃ B : ℕ → E →L[ℝ] E, Tendsto B atTop (𝓝 (ContinuousLinearMap.id ℝ E)) ∧
      ∀ j x, A j x = p (B j x) := by
  obtain ⟨s,hs⟩ := p.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let B (i : ℕ) := ContinuousLinearMap.id ℝ E + s.toContinuousLinearMap.comp (A i - p)
  refine ⟨B,norm_tends (fun x => ?_),fun j x => ?_⟩
  · have t := (s.continuous_of_finiteDimensional.tendsto _).comp
      ((h x).sub (tendsto_const_nhds (x := p x)))
    rw [sub_self,map_zero] at t
    simpa only [add_zero] using! t.const_add x
  · change A j x = p (x + s (A j x - p x))
    rw [map_add,show p (s (A j x - p x)) = _ from LinearMap.congr_fun hs _,LinearMap.id_apply,
      add_sub_cancel]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {D : E →L[ℝ] E} (inv : D.det ≠ 0)
    {f : E → ℝ} (hf : Continuous f)
include inv hf

omit hf in
theorem change_integrable (int : Integrable f μ) : Integrable (fun x => f (D x)) μ := by
  apply Integrable.comp_measurable (f := D.toLinearMap) _ D.continuous.measurable
  rw [μ.map_linearMap_addHaar_eq_smul_addHaar inv]
  exact int.smul_measure ENNReal.ofReal_ne_top

theorem change_variables :
    |D.det| * (∫ x, f (D x) ∂μ) = ∫ x, f x ∂μ := by
  have eq := integral_map (μ := μ) (φ := D.toLinearMap) D.continuous.aemeasurable
    (f := f) hf.aestronglyMeasurable
  rw [μ.map_linearMap_addHaar_eq_smul_addHaar inv,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at eq
  change |D.det| * (∫ x, f (D.toLinearMap x) ∂μ) = _
  rw [← eq,← mul_assoc,abs_inv]
  change |D.det| * |D.det|⁻¹ * _ = _
  rw [mul_inv_cancel₀ (abs_ne_zero.mpr inv),one_mul]

end QINilpotent.PaperI.Moving.Perturbation
