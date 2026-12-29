module

public import QINilpotent.PaperI.EstimateRockland.Positive
public import QINilpotent.PaperI.EstimateHeat.Invert

/-! Spatial integration by parts between a heat kernel slice and a
compact test. Only the test factor needs compact support. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

namespace Heat
open Operator
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c) (X : ι → L)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem mixed_int (f : 𝓢(L, ℝ)) (φ : Kernel e) :
    Integrable (fun x => f x * value φ x) ν :=
  (f.continuous.mul (value_smooth φ).continuous).integrable_of_hasCompactSupport
    (value_compact φ).mul_left

noncomputable def mixed : 𝓢(L, ℝ) →ₗ[ℝ] Kernel e →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f φ => ∫ x, f x * value φ x ∂ν)
    (fun f g φ => by
      change (∫ x, (f x + g x) * value φ x ∂ν) = _
      simp only [add_mul]
      exact integral_add (mixed_int ν f φ) (mixed_int ν g φ))
    (fun r f φ => by
      change (∫ x, r * f x * value φ x ∂ν) = _
      simp only [mul_assoc,integral_const_mul,smul_eq_mul])
    (fun f φ ψ => by
      change (∫ x, f x * (value φ x + value ψ x) ∂ν) = _
      simp only [mul_add]
      exact integral_add (mixed_int ν f φ) (mixed_int ν f ψ))
    (fun r f φ => by
      change (∫ x, f x * (r * value φ x) ∂ν) = _
      simp only [mul_left_comm _ r,integral_const_mul,smul_eq_mul])

theorem mixed_ibp (v : L) (f : 𝓢(L, ℝ)) (φ : Kernel e) :
    mixed ν (leftS H.central v f) φ =
      -mixed ν f (testField H.central.smooth univ v φ) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have := haar_exp e δ H.smooth ν
  let p : G → ℝ := f ∘ e.exp.symm
  have sp : smooth e p := chart_smooth e f.smooth'
  let u := fun y => p y * φ.val y
  have su : smooth e u := ContDiff.mul sp (test_smooth φ)
  have h := Forms.integral_field_zero H (ν.map e.exp) su (test_compact φ).mul_left v
  rw [integral_map e.exp.measurable.aemeasurable
    (su.field H.smooth v).continuous.aestronglyMeasurable] at h
  have eq (x : L) : field e v u (e.exp x) =
      leftS H.central v f x * value φ x +
      f x * value (testField H.central.smooth univ v φ) x := by
    have d := (field_zero H.smooth sp (e.exp x) v).mul
      (field_zero H.smooth (test_smooth φ) (e.exp x) v)
    rw [zero_smul,e.zero,mul_one,show p (e.exp x) = f x by simp [p]] at d
    rw [leftS_eq]
    exact (field_zero H.smooth su (e.exp x) v).unique d
  simp_rw [eq] at h
  rw [integral_add (mixed_int ν _ _) (mixed_int ν _ _)] at h
  exact eq_neg_of_add_eq_zero_left h

theorem spatial_adjoint (P : Operator ι) (f : 𝓢(L, ℝ)) (φ : Kernel e) :
    mixed ν (onS H.central X P f) φ =
      mixed ν f (onK H.central.smooth X (adj P) φ) := by
  induction P using FreeAlgebra.induction generalizing f φ with
  | grade0 t =>
    rw [adj_constant,AlgHom.commutes,AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,smul_apply,
      LinearMap.smul_apply,map_smul,LinearMap.smul_apply,map_smul]
    rfl
  | grade1 i =>
    rw [adj_letter,map_neg,LinearMap.neg_apply,map_neg,onS_letter,onK_letter X H.central.smooth]
    exact mixed_ibp ν H _ _ _
  | mul P Q ih jh =>
    rw [adj_mul,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ih,jh]
  | add P Q ih jh =>
    rw [map_add,map_add,map_add,add_apply,LinearMap.add_apply,
      map_add,LinearMap.add_apply,map_add,ih,jh]

end Heat

end QINilpotent.PaperI.Estimates
