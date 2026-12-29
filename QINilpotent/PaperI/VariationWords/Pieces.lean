module

public import QINilpotent.PaperI.VariationWords.Uniform

/-! Each divided segment has limits in both readings. Compactness is needed only in finite-dimensional vector spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}

theorem bounded_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℕ → E} {C : ℝ} (h : ∀ᶠ n in (l : Filter ℕ), ‖a n‖ ≤ C) :
    ∃ b, Tendsto a (l : Filter ℕ) (𝓝 b) ∧ ‖b‖ ≤ C := by
  have hm : ∀ᶠ n in (l : Filter ℕ), a n ∈ closedBall (0:E) C := by
    simpa only [mem_closedBall,dist_zero_right] using h
  obtain ⟨b,hb,h'⟩ := (isCompact_closedBall (0:E) C).ultrafilter_le_nhds' (l.map a) hm
  exact ⟨b,h',by simpa only [mem_closedBall,dist_zero_right] using hb⟩

namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]

theorem pieces (w : List V) (v : V) {S : Set ℝ} (hS : IsCompact S) (cv : Convex ℝ S) :
    ∃ C D : ℝ, ∀ {s t : ℝ}, Short S s t → ∃ b c,
      Tendsto (fun n => m.piece₂ n w v s t) (l : Filter ℕ) (𝓝 b) ∧
      Tendsto (fun n => m.piece₃ n w v s t) (l : Filter ℕ) (𝓝 c) ∧
      ‖b‖ ≤ C * scale s t ^ 2 ∧ ‖c‖ ≤ D * scale s t ^ 2 := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,hK,ctrl⟩ := m.controls w v hS
  obtain ⟨C,_,two⟩ := segment₂ H.truncation hK
  obtain ⟨D,_,three⟩ := segment₃ H.truncation hK
  refine ⟨C,D,?_⟩
  intro s t st
  obtain ⟨b,hb,h₂⟩ := bounded_limit (a := fun n => m.piece₂ n w v s t)
    (ctrl.mono fun n h => two cv (m.trace n w v) h st)
  obtain ⟨c,hc,h₃⟩ := bounded_limit (a := fun n => m.piece₃ n w v s t)
    (ctrl.mono fun n h => three cv (m.trace n w v) h st)
  exact ⟨b,c,hb,hc,h₂,h₃⟩

end Motion

end QINilpotent.PaperI.Geometry.Variation
