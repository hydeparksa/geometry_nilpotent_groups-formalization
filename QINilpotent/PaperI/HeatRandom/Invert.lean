module

public import QINilpotent.PaperI.HeatRandom.Recover

/-! Heat inversion for random distributions, including pairings of infinite variance. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} {W : Raw L Ω} {z : Ω → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {u : Family e μ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {a : ι → ℕ} (ha : ∀ j, 0 < a j) (hv : ∀ j r, A.act r (i (v j)) = r^a j • i (v j))
    {α : ℝ}

include ha hv

theorem invert_random (hd : 0 < d)
    {Y : Ω → κ → L} {P : Operator κ}
    (O : ∀ ω, Octave A ν (onS H.central (Y ω) P) hq)
    (hom : ∀ ω, HomogeneousS A d (onS H.central (Y ω) P))
    (hz : PolyMoments μ z)
    (hg : Rapid z (fun ω => ((O ω).primitive : L → ℝ)))
    (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (hu : Localise.Random e μ W)
    (res : RawHigh e μ (Square μ) ν (applied H.central Y P W)) :
    RawHigh e μ (Square μ) ν W := by
  obtain ⟨N,h⟩ := long_words A ν hq H v ha hv hd O hom hz hg hα scale order res
  exact Localise.recover H v (squareCosts μ) hu order (m := N) h

end Heat

end QINilpotent.PaperI.Estimates
