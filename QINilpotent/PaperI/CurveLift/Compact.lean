module

public import QINilpotent.PaperI.CurveLift.Samples

/-! Pointwise compactness needs just the eventual bound for each pair of times. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} (P : Horizontal e D V)
variable {I : Type*} {l : Ultrafilter I} {f : I → ℝ → G}

theorem compact_curves [LocallyCompactSpace G] (D : Dilations G)
    (base : ∀ᶠ j in (l : Filter I), f j 0 = 1)
    (bnd : ∀ s t, ∀ᶠ j in (l : Filter I), dist (f j s) (f j t) ≤ K * dist s t) :
    ∃ g : ℝ → G, g 0 = 1 ∧ LipschitzWith K g ∧
      ∀ t, Tendsto (fun j => f j t) (l : Filter I) (𝓝 (g t)) := by
  have point (t : ℝ) : ∃ z, Tendsto (fun j => f j t) (l : Filter I) (𝓝 z) := by
    have mem : Metric.closedBall (1 : G) (K * dist t 0) ∈ l.map (fun j => f j t) := by
      rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
      change ∀ᶠ j in (l : Filter I), f j t ∈ _
      filter_upwards [base,bnd t 0] with j h hj
      rw [h] at hj
      exact Metric.mem_closedBall.mpr hj
    obtain ⟨z,_,hz⟩ := (compact_ball_one D _).ultrafilter_le_nhds' _ mem
    exact ⟨z,by rwa [Ultrafilter.coe_map] at hz⟩
  choose g h using point
  exact ⟨g,tendsto_nhds_unique_of_eventuallyEq (h 0) tendsto_const_nhds base,
    LipschitzWith.of_dist_le_mul fun s t => le_of_tendsto ((h s).dist (h t)) (bnd s t),h⟩

end QINilpotent.PaperI.Geometry
