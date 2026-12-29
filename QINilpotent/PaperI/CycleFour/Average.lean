module

public import QINilpotent.PaperI.CycleFour.Regular

/-! Translating the averaging kernel on the fourth-moment space. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
    [ν.IsHaarMeasure] (hS : S.Strong) (law : smoothLaw e) (φ : Test e univ)
namespace FourthAction
variable (R : FourthAction S) (x : Fourth μ)

noncomputable def mollify := ∫ g, φ.val g • R.T g x ∂ν

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem integrable : Integrable (fun g => φ.val g • R.T g x) ν :=
  ((test_cont φ).smul (R.strong x)).integrable_of_hasCompactSupport
    ((test_compact φ).smul_right (f' := fun g => R.T g x))

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem mollify_embed : embed (R.mollify ν φ x) = Action.avg ν φ (embed x) S := by
  rw [mollify,← ContinuousLinearMap.integral_comp_comm _ (R.integrable ν φ x),Action.avg]
  simp only [map_smul,R.lift]

omit [FiniteDimensional ℝ L] in
theorem translated (g : G) : R.T g (R.mollify ν φ x) =
    ∫ y, φ.val (g⁻¹*y) • R.T y x ∂ν := by
  rw [mollify,← ContinuousLinearMap.integral_comp_comm _ (R.integrable ν φ x),
    ← integral_mul_left_eq_self (fun y => φ.val (g⁻¹*y) • R.T y x) g]
  simp only [map_smul,inv_mul_cancel_left,map_mul,mul_apply_eq_comp]

open Metric
open scoped Pointwise ContDiff
include law in
theorem mollify_graph :
    ∃ d : L →ₗ[ℝ] Fourth μ, R.Graph e (R.mollify ν φ x) d := by
  let _ := e.exp.t2Space
  let F : L × L × Fourth μ → Fourth μ := fun p => φ.val (e.exp (e.product (-p.1,p.2.1))) • p.2.2
  let data : G → L × Fourth μ := fun g => (e.exp.symm g,R.T g x)
  have hc : Continuous data := e.exp.symm.continuous.prodMk (R.strong x)
  have hf : ContDiff ℝ ∞ F :=
    ((show ContDiff ℝ ∞ (φ.val ∘ e.exp) from test_smooth φ).comp
      (ContDiff.comp law (contDiff_fst.neg.prodMk contDiff_snd.fst))).smul contDiff_snd.snd
  let K := (e.exp '' closedBall (0 : L) 1) * tsupport φ.val
  have hk : IsCompact K :=
    ((isCompact_closedBall _ _).image e.exp.continuous).mul (test_compact φ)
  let A (b : L) := R.T (e.exp b) (R.mollify ν φ x)
  have he : A =ᶠ[𝓝 0] fun b => ∫ g in K, F (b,data g) ∂ν := by
    filter_upwards [closedBall_mem_nhds (0 : L) zero_lt_one] with b hb
    unfold A
    rw [R.translated ν φ x]
    have he (y : G) : F (b,data y) = φ.val ((e.exp b)⁻¹*y) • R.T y x := by
      simp [F,ExpChart.product,e.neg,data]
    simp only [he]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hz : φ.val ((e.exp b)⁻¹*y) = 0 := by
      by_contra hn
      exact hy (Set.mem_mul.mpr ⟨e.exp b,⟨b,hb,rfl⟩,_,subset_tsupport _ hn,mul_inv_cancel_left _ _⟩)
    rw [hz,zero_smul]
  have hd := (Profile.derivative ν hk hc hf 0).congr_of_eventuallyEq he
  refine ⟨(fderiv ℝ A 0).toLinearMap,fun a => ?_⟩
  have h0 := (hasDerivAt_id' (0:ℝ)).smul_const a
  simpa only [zero_smul,one_smul,Function.comp_def] using!
    (show HasFDerivAt A (fderiv ℝ A 0) ((0:ℝ) • a) from by rw [zero_smul]; exact hd.differentiableAt.hasFDerivAt).comp_hasDerivAt 0 h0

end FourthAction

end QINilpotent.PaperI.Mark
