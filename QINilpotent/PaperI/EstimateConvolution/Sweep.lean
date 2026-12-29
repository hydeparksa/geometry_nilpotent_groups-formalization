module

public import QINilpotent.PaperI.EstimateConvolution.Derivative
public import QINilpotent.PaperI.EstimateShell.Basic

/-! Scale-dependent translations of one factor of a convolution. Including
the scale in the Schwartz variables controls the approach to the identity
and gives uniform bounds for the normalised kernels at infinity. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)

noncomputable def sweepIntegrand (A : GradedScale e) (left : Bool)
    (f g : L → ℝ) (p : (ℝ × L) × L) : ℝ :=
  cutoff ℝ p.1.1 * g (move e left p.1.2 (-A.act p.1.1 p.2)) * f p.2

include C in
theorem rapid_sweep_integrand (left : Bool) {I : Type*} {z : I → ℝ} {f g : I → L → ℝ}
    (hf : Rapid z f) (hg : Rapid z g) :
    Rapid z (fun i => sweepIntegrand A left (f i) (g i)) := by
  let t := (Rapid.compact z (cutoff ℝ).hasCompactSupport (cutoff ℝ).contDiff).tensor hg
  have p := PolynomialMap.linear (LinearMap.fst ℝ (ℝ × L) L)
  have s := p.map (LinearMap.fst ℝ ℝ L)
  have x := p.map (LinearMap.snd ℝ ℝ L)
  have y := PolynomialMap.linear (LinearMap.snd ℝ (ℝ × L) L)
  have r := A.polynomial.comp (s.pair y)
  have a := (s.pair (move_polynomial C left x r.neg)).pair y
  have b := (s.pair (move_polynomial C left x r)).pair y
  exact (t.tensor hf).change (polynomial_temperate a) (polynomial_temperate b)
    (fun p => Prod.ext (Prod.ext rfl (move_cancel left _ _)) rfl)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

noncomputable def sweepJoint (C : CentralFiltration e c) (A : GradedScale e)
    (ν : Measure L) [IsAddHaarMeasure ν] (left : Bool) (f g : 𝓢(L, ℝ)) : 𝓢(ℝ × L, ℝ) :=
  ((rapid_sweep_integrand C A left (Rapid.unit f) (Rapid.unit g)).integral ν).schwartz ()

noncomputable def sweep (C : CentralFiltration e c) (A : GradedScale e)
    (ν : Measure L) [IsAddHaarMeasure ν] (left : Bool) (s : ℝ) (f g : 𝓢(L, ℝ)) :=
  sliceMap (sweepJoint C A ν left f g) s

theorem sweep_apply (left : Bool) {s : ℝ} (hs : ‖s‖ ≤ 1) (f g : 𝓢(L, ℝ)) (x : L) :
    sweep C A ν left s f g x = ∫ y, g (move e left x (-A.act s y)) * f y ∂ν := by
  change (∫ y, sweepIntegrand A left f g ((s,x),y) ∂ν) = _
  simp only [sweepIntegrand,cutoff_one hs,one_mul]

theorem sweep_continuous (left : Bool) (f g : 𝓢(L, ℝ)) :
    Continuous (fun s => sweep C A ν left s f g) :=
  slice_continuous (sweepJoint C A ν left f g)

theorem rapid_sweep (left : Bool) {I : Type*} {z : I → ℝ} {f g : I → 𝓢(L, ℝ)}
    (hf : Rapid z (fun i => (f i : L → ℝ))) (hg : Rapid z (fun i => (g i : L → ℝ)))
    (s : I → ℝ) :
    Rapid z (fun i => (sweep C A ν left (s i) (f i) (g i) : L → ℝ)) :=
  ((rapid_sweep_integrand C A left hf hg).integral ν).slice s

end QINilpotent.PaperI.Estimates
