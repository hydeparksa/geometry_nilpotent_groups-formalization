module

public import QINilpotent.PaperI.AuditExamples.Threshold

/-! The integral test is necessary already on the regular ergodic bilipschitz Heisenberg hulls with the identity first marking. The positive half applies to every regular hull. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set
open Filter Topology MeasureTheory Cuts Mark PaperII.Weak Scaling Hull Paths
open scoped RealInnerProductSpace ENNReal NNReal

noncomputable local instance : MetricSpace H := Paths.metric e smooth
local instance : IsIsometricSMul H H := Paths.left e smooth

def Forces (w : ℝ → ℝ) :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : RegularHull μ e e), (∀ ω, SmoothSample e e (A.map ω)) → UniformFrames e e A.map →
    (∃ K : ℝ≥0, ∀ ω, LipschitzWith K (A.map ω) ∧ AntilipschitzWith K (A.map ω) ∧
      Function.Surjective (A.map ω)) → A.firstMark O.p = O.p → A.Growth O.p w →
    ∃ B : V →L[ℝ] ℝ, ∀ P, ScalarCuts e A.shift.koopman P → ∀ z, A.Primitive P O.p z →
      ∀ a, Tendsto (fun j => A.secondSeq O.p O.q O.γ z j a) atTop (𝓝 (B a))

theorem sharp {w : ℝ → ℝ} (hw : Threshold.Envelope w) :
    Forces w ↔ Threshold.IntegrableGrowth w := by
  constructor
  · intro f
    by_contra div
    obtain ⟨U⟩ := Pulse.counterexample hw div
    obtain ⟨B,hB⟩ := f _ _ U.hull U.regular.smooth U.regular.uniform U.regular.bilipschitz
      U.regular.first U.growth
    apply U.full.2.1
    refine ⟨B,fun P hP z hz a => ?_⟩
    have h := hB _ (U.L.family.hull_cuts U.L.joint_action hP)
      z (U.L.family.hull_primitive U.L.joint_action hz) a
    simp_rw [Pulse.Counterexample.hull,U.L.family.hull_second] at h
    exact h
  · intro integrable Ω _ μ _ A _ _ _ _ h
    obtain ⟨Q,hQ⟩ := A.threshold C C (subdivision e smooth) (subdivision e smooth) O hw h
    obtain ⟨B,hB⟩ := hQ.converges integrable
    refine ⟨B,fun P hP z hz a => ?_⟩
    simp_rw [← hQ.formula]
    exact (ContinuousLinearMap.apply ℝ ℝ a).continuous.continuousAt.tendsto.comp (hB P hP z hz)

end QINilpotent.PaperI.Examples.Heis
