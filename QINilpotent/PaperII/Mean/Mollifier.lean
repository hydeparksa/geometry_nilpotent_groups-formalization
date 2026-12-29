module

public import QINilpotent.Common.Centre
public import QINilpotent.PaperII.Kernel.Rescale
public import QINilpotent.PaperII.Weak.Regular
public import QINilpotent.PaperII.Volume.Haar

/-! Even non-negative mollifiers of mass one and arbitrarily small
support. Their logarithmic centre is the identity. -/
@[expose] public section
namespace QINilpotent.PaperII
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]

structure Mollifier (e : ExpChart G L) (μ : Measure G) where
  test : Kernel e
  nonneg : 0 ≤ test.val
  even : ∀ x, test.val x⁻¹ = test.val x
  mass : (∫ y, test.val y ∂μ) = 1

namespace Mollifier

omit [IsTopologicalGroup G] in
theorem small (e : ExpChart G L) (μ : Measure G) [IsHaarMeasure μ] {U : Set G}
    (hu : U ∈ 𝓝 (1 : G)) : ∃ φ : Mollifier e μ, tsupport φ.test.val ⊆ U := by
  obtain ⟨ψ,hψ,hn,h₁⟩ := test_bump (e := e) hu (subset_univ _)
  let f (x : G) := ψ.val x * ψ.val x⁻¹
  have sm : smooth e f := by
    have comp := (value_smooth ψ).mul ((value_smooth ψ).comp (contDiff_id.neg))
    simpa only [smooth,f,value,Function.comp_def,id,e.neg] using! comp
  have hs : HasCompactSupport f := (test_compact ψ).mul_right
  have hf : 0 ≤ f := fun y => mul_nonneg (hn y) (hn _)
  let a := ∫ y, f y ∂μ
  have ha : 0 < a := sm.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 1) hs hf (by simp [f,h₁])
  let χ : Kernel e := a⁻¹ • (⟨f,sm,hs,subset_univ _⟩ : Kernel e)
  have eq (x : G) : χ.val x = a⁻¹ • f x := rfl
  have nn : 0 ≤ χ.val := fun y => mul_nonneg (inv_nonneg.mpr ha.le) (hf y)
  have ev (x : G) : χ.val x⁻¹ = χ.val x := by rw [eq,eq]; simp only [f,inv_inv,mul_comm]
  have mass : (∫ y, χ.val y ∂μ) = 1 := by
    change (∫ y, a⁻¹ • f y ∂μ) = 1
    rw [integral_smul,smul_eq_mul]
    exact inv_mul_cancel₀ ha.ne'
  exact ⟨⟨χ,nn,ev,mass⟩,(tsupport_smul_subset_right (fun _ => a⁻¹) f).trans
    (tsupport_mul_subset_left.trans hψ)⟩

variable (φ : Mollifier e μ) (H : Stratified e D i c)

include H in
theorem log_zero : (∫ y, φ.test.val y • e.exp.symm y ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_inv e D μ H.smooth
  have neg (y : G) : e.exp.symm y⁻¹ = -e.exp.symm y := by
    apply e.exp.injective
    simp [e.neg]
  have eq := integral_inv_eq_self (fun y => φ.test.val y • e.exp.symm y) μ
  simp only [φ.even,neg,smul_neg,integral_neg] at eq
  apply (smul_eq_zero.mp (show (2 : ℝ) • (∫ y, φ.test.val y • e.exp.symm y ∂μ) = 0 by
    rw [two_smul,← neg_eq_iff_add_eq_zero]
    exact eq)).resolve_left
  norm_num

theorem centre_id : H.central.centre μ φ.test.val id = 1 := by
  rw [H.central.centre_iff μ (test_cont φ.test) (test_compact φ.test) φ.mass continuous_id]
  simpa only [inv_one,one_mul,id] using φ.log_zero H

end Mollifier
end QINilpotent.PaperII
