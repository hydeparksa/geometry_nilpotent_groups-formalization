module

public import QINilpotent.PaperI.EstimateRockland.Skew
public import QINilpotent.PaperI.EstimateOperator.Action
public import QINilpotent.PaperII.Forms.Stokes

/-! Skew symmetry of the regular action, with respect to the given
normalisation of Lebesgue measure in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

namespace Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*}

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem pair_int (φ ψ : Kernel e) :
    Integrable (fun x => value φ x * value ψ x) ν :=
  ((value_smooth φ).continuous.mul (value_smooth ψ).continuous).integrable_of_hasCompactSupport
    (value_compact φ).mul_right

noncomputable def regularPair : Kernel e →ₗ[ℝ] Kernel e →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ ψ : Kernel e => ∫ x, value φ x * value ψ x ∂ν)
    (fun φ ψ χ => by
      change (∫ x, (value φ x + value ψ x) * value χ x ∂ν) = _
      simp only [add_mul]
      exact integral_add (pair_int ν φ χ) (pair_int ν ψ χ))
    (fun r φ ψ => by
      change (∫ x, r * value φ x * value ψ x ∂ν) = _
      simp only [mul_assoc,integral_const_mul,smul_eq_mul])
    (fun φ ψ χ => by
      change (∫ x, value φ x * (value ψ x + value χ x) ∂ν) = _
      simp only [mul_add]
      exact integral_add (pair_int ν φ ψ) (pair_int ν φ χ))
    (fun r φ ψ => by
      change (∫ x, value φ x * (r * value ψ x) ∂ν) = _
      simp only [mul_left_comm _ r,integral_const_mul,smul_eq_mul])

variable (H : Stratified e δ i c)

theorem ibp (v : L) (φ ψ : Kernel e) :
    regularPair ν (testField H.central.smooth univ v φ) ψ =
      -regularPair ν φ (testField H.central.smooth univ v ψ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have := haar_exp e δ H.smooth ν
  let f : G → ℝ := fun x => φ.val x * ψ.val x
  have sf : smooth e f := (value_smooth φ).mul (value_smooth ψ)
  have h := Forms.integral_field_zero H (ν.map e.exp) sf (test_compact φ).mul_right v
  rw [integral_map e.exp.measurable.aemeasurable
    (sf.field H.smooth v).continuous.aestronglyMeasurable] at h
  have eq (x : L) : field e v f (e.exp x) =
      value (testField H.central.smooth univ v φ) x * value ψ x +
      value φ x * value (testField H.central.smooth univ v ψ) x := by
    have d := (field_zero H.smooth (test_smooth φ) (e.exp x) v).mul
      (field_zero H.smooth (test_smooth ψ) (e.exp x) v)
    rw [zero_smul,e.zero,mul_one] at d
    exact (field_zero H.smooth sf (e.exp x) v).unique d
  simp_rw [eq] at h
  rw [integral_add (pair_int ν _ _) (pair_int ν _ _)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem regular_skew (X : ι → L) :
    Skew (regularPair (e := e) ν) (fun j => testField H.central.smooth univ (X j)) where
  symm _ _ := integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  pos _ := integral_nonneg (fun _ => mul_self_nonneg _)
  anti j := ibp ν H (X j)

end Operator

end QINilpotent.PaperI.Estimates
