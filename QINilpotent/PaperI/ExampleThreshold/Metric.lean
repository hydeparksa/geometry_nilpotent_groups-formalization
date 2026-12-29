module

public import QINilpotent.PaperI.ExampleThreshold.Slow
public import QINilpotent.PaperI.ThresholdPhysical.Positive

/-! Connecting the pointwise counterexample to the metric hypothesis of the upper bound. Even on this restricted class of smooth Heisenberg families, universal convergence is equivalent to the integral test. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace
open Threshold (radius radius_one)

open Threshold (Envelope IntegrableGrowth MetricBound)
variable {w : ℝ → ℝ}

namespace Law
variable {P : Schedule} (L : Law P)


theorem moments (h : L.Control w) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, length e g ≤ r → ∀ p : ℝ≥0∞, 1 ≤ p →
      lpNorm (Threshold.error O e L.family.F L.family.θ g) p L.μ ≤ K * min (w r) (√r) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,fun r hr g hg p hp => ?_⟩
  have hc : 0 ≤ K * min (w r) (√r) :=
    (norm_nonneg _).trans (b _ hr _ hg (fun _ => Lattice.proj 1))
  refine (lpNorm_mono_real (memLp_const (K * min (w r) (√r))) (b _ hr _ hg)).trans ?_
  rw [Scaling.lp_const hp,Real.norm_of_nonneg hc]

theorem metric (h : L.Control w) :
    let _ := Paths.metric e smooth
    MetricBound O e L.family.F L.family.θ w := by
  let _ := Paths.metric e smooth
  obtain ⟨K,hK,b⟩ := L.moments h
  refine ⟨K,hK.le,fun r hr g hg => ?_⟩
  change length e (1⁻¹*g) ≤ r at hg
  rw [inv_one,one_mul] at hg
  exact (b _ hr _ hg 2 (by norm_num)).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le)

end Law

def Universal (w : ℝ → ℝ) :=
  let _ := Paths.metric e smooth
  ∀ (A : Type) [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (T : System μ) (F : Family T), F.Identity → MetricBound O e F.F F.θ w →
    Threshold.Contact.Agrees T.S ((Mark.initial e T.S e F.θ).original O)
      ((Mark.initial e T.S e F.θ).B O)

theorem threshold (hw : Envelope w) : Universal w ↔ IntegrableGrowth w := by
  constructor
  · intro h
    by_contra div
    obtain ⟨U⟩ := counterexample hw div
    exact U.full.2.1 (h Ω U.L.μ U.L.T U.L.family U.L.identity (U.L.metric U.control))
  let _ := Paths.metric e smooth
  have : IsIsometricSMul H H := Paths.left e smooth
  intro hi A _ μ _ T F id bound
  obtain ⟨x,hx⟩ := (Threshold.positive C C O hw (F.marked id) bound).converges hi
  refine ⟨x,fun P hp z hz v => ?_⟩
  exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp (hx P hp z hz)

end QINilpotent.PaperI.Examples.Pulse
