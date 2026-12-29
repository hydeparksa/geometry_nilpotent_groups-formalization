module

public import QINilpotent.PaperI.HeatRandom.Scale

/-! Recover a simultaneous estimate on high tests without an L² assumption on low moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {W : Raw L Ω}
variable {P : (ℕ → Ω → ℝ) → Prop} [MeasurableSpace L] {ν : Measure L} {m : ℕ}
    {r : ℕ → Ω → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    [FiniteDimensional ℝ L] [BorelSpace L] [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c) (v : Basis ι ℝ V)

namespace Localise
open OrthogonalAction

theorem recover (C : Costs P) (h : Random e μ W) (order : FixedOrder μ W)
    (t : ∀ l : List ι, l.length = m →
      RawTested e μ P ν 0 (pre (rightW H.central (i ∘ v) l) W)) :
    RawHigh e μ P ν W := by
  obtain ⟨r,u,p,hu⟩ := represent h order
  have b : High (scaledCost P r) ν u := by
    refine hu.recover H (costs C r) v (m := m) (fun l hl => ?_)
    exact (tested p).mpr (t l hl)
  obtain ⟨k,g⟩ := b.raw hu
  exact ⟨k,(tested p).mp g⟩

end Localise

end QINilpotent.PaperI.Estimates
