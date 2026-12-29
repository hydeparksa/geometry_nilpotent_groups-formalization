module

public import QINilpotent.PaperI.CutTests.Average

/-! Differentiating a translated average on a fixed compact window. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology MeasureTheory Measure PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E}
namespace Action
variable [CompleteSpace E] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (hS : S.Strong) (φ : Test e univ) (x : E)
variable [FiniteDimensional ℝ L]
open Metric
open scoped Pointwise

include hS in
theorem smooth_avg (law : smoothLaw e) : S.Smooth e (avg μ φ x S) := by
  let _ := e.exp.t2Space
  let F : L × L × E → E := fun p => φ.val (e.exp (e.product (-p.1,p.2.1))) • p.2.2
  let data : G → L × E := fun g => (e.exp.symm g,S.T g x)
  have hc : Continuous data := e.exp.symm.continuous.prodMk (hS x)
  have hf : ContDiff ℝ ∞ F :=
    ((show ContDiff ℝ ∞ (φ.val ∘ e.exp) from test_smooth φ).comp
      (ContDiff.comp law (contDiff_fst.neg.prodMk contDiff_snd.fst))).smul contDiff_snd.snd
  unfold Smooth smooth
  rw [contDiff_iff_contDiffAt]
  intro a
  let K := (e.exp '' closedBall a 1) * tsupport φ.val
  have hk : IsCompact K :=
    ((isCompact_closedBall a 1).image e.exp.continuous).mul (test_compact φ)
  apply (Profile.smooth_integral μ hk hc hf).contDiffAt.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds a zero_lt_one] with b hb
  rw [Function.comp_apply,avg_translate μ hS]
  have he (y : G) : F (b,data y) = φ.val ((e.exp b)⁻¹*y) • S.T y x := by
    simp [F,ExpChart.product,e.neg,data]
  simp only [he]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
  have hz : φ.val ((e.exp b)⁻¹*y) = 0 := by
    by_contra hn
    exact hy (Set.mem_mul.mpr ⟨e.exp b,⟨b,hb,rfl⟩,_,subset_tsupport _ hn,mul_inv_cancel_left _ _⟩)
  rw [hz,zero_smul]

end Action

end QINilpotent.PaperI.Cuts
