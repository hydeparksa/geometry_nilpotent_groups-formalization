module

public import QINilpotent.PaperI.EstimatePotential.Integral
public import QINilpotent.PaperI.EstimatePotential.Dense

/-! Realisation of a continuous, polynomially growing Hilbert-valued
potential as a random distribution of deterministic finite order. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
open Mark
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {f : L → Hilbert μ} {m b : ℕ} {C : ℝ}

theorem realise {G : Type*} [Group G] [MetricSpace G] (e : ExpChart G L)
    (hf : Continuous f) (bound : ∀ x, ‖f x‖ ≤ C * (1+‖x‖)^b) :
    ∃ w : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ,
      (∀ φ : 𝓢(L, ℝ), ∀ᵐ ω ∂μ, w ω φ = (∫ x, φ x • f x ∂ν) ω) ∧
        ∀ᵐ ω ∂μ, Heat.OrderAt (b+ν.integrablePower) (w ω) := by
  obtain ⟨S,hd,hc⟩ := dense e
  have hi := intMajorant ν hf bound
  obtain ⟨w,hw,bo⟩ := random hd hc (normAt_continuous _) (normAt_zero _)
    (pairing ν hf hi) (pairing_bound ν hf hi)
  exact ⟨w,hw,bo.mono fun _ h => orderAt h⟩

end Potential

end QINilpotent.PaperI.Estimates
