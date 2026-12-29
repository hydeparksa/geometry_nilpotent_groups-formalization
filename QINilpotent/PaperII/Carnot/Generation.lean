module

public import QINilpotent.Common.OpenChart
public import QINilpotent.PaperII.Carnot.Truncation

/-! Horizontal exponentials generate the whole group by finite
products. No closure operation is needed in the topological sense. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

include H in
theorem generate_of_contains {S : Subgroup G} (h : ∀ v, e.exp (i v) ∈ S) : S = ⊤ := by
  have first (v : V) : i v ∈ e.directions S := by
    apply ExpChart.mem_directions
    intro t
    rw [← map_smul]
    exact h _
  exact ExpChart.top_of_directions H.smooth
    (H.eq_top first (fun v _ hy => ExpChart.ad_directions H.smooth (first v) hy))

theorem generates : generates H.horizontal := by
  apply H.generate_of_contains
  intro v
  apply Subgroup.subset_closure
  exact (H.horizontal.mem_generators ⊤).mpr ⟨v,Submodule.mem_top,rfl⟩

end QINilpotent.PaperII.Stratified
