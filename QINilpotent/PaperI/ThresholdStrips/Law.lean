module

public import QINilpotent.PaperI.ExampleHeis.Ordinary
public import QINilpotent.PaperI.StationaryVelocity.Data

/-! The sampling law used by the strip construction. The two translation directions commute and reflection reverses the horizontal direction. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

structure Law (R : ℕ → ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  S : Action H (Hilbert μ)
  shift : H → Ω → Ω
  mp : ∀ g, MeasurePreserving (shift g) μ μ
  one : ∀ ω, shift 1 ω = ω
  mul : ∀ g h ω, shift (g*h) ω = shift h (shift g ω)
  plane : ∀ g h : H, g.x = h.x → g.y = h.y → shift g = shift h
  acts : ∀ g u, ⇑(S.T g u) =ᵐ[μ] u ∘ shift g
  strong : S.Strong
  stationary : Stationary S
  k : Ω → ℕ
  y : Ω → ℝ
  x : Ω → ℝ
  measurable_k : Measurable k
  measurable_y : Measurable y
  measurable_x : Measurable x
  here : ∀ ω, y ω ∈ Ico 0 (R (k ω))
  same : ∀ ω (g : H), y ω + g.y ∈ Ico 0 (R (k ω)) →
    k (shift g ω) = k ω ∧ y (shift g ω) = y ω + g.y ∧
      ∃ n : ℤ, x (shift g ω) = x ω + g.x / R (k ω) + n * (2 * Real.pi)
  C : ℝ
  pos : 0 < C
  law : ∀ i (f : Plane → ℝ), Continuous f →
    (∫ ω in {ω | k ω = i}, f (x ω,y ω / R i) ∂μ) =
      C * (R i)^(-(1/2 : ℝ)) * ∫ s in Ico (0:ℝ) 1,
        (2 * Real.pi)⁻¹ * ∫ t in Ico 0 (2 * Real.pi), f (t,s)
  ι : Ω → Ω
  preserve : MeasurePreserving ι μ μ
  invol : Function.Involutive ι
  reverse : ∀ (g : H) ω, ι (shift g ω) = shift ⟨-g.x,g.y,0⟩ (ι ω)
  ik : ∀ ω, k (ι ω) = k ω
  iy : ∀ ω, y (ι ω) = y ω
  ix : ∀ ω, ∃ n : ℤ, x (ι ω) = Real.pi - x ω + n * (2 * Real.pi)

attribute [instance] Law.meas Law.prob

end Threshold.Strips

end QINilpotent.PaperI
