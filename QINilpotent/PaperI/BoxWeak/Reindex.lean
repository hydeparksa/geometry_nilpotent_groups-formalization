module

public import QINilpotent.PaperI.BoxWeak.Basis

/-! Vanishing of all words of a given length is independent of the chosen horizontal frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {D : Dilations G} (P : Horizontal e D V)
    [FiniteDimensional ℝ V] (B : V ≃ₗ[ℝ] V)
variable [IsTopologicalGroup G] (law : smoothLaw e)

theorem killed_original {n : ℕ} {u : Functional e univ}
    (h : killed (horizontal law univ (targetFrame P B).incl) n u) :
    killed (horizontal law univ P.incl) n u := by
  have eq : (fun v => horizontal law univ (targetFrame P B).incl (B v)) =
      ⇑(horizontal law univ P.incl) := by
    funext v
    change weakField law univ (P.incl (B.symm (B v))) = weakField law univ (P.incl v)
    rw [B.symm_apply_apply]
  rw [← eq]
  exact h.reindex B

end QINilpotent.PaperI.Geometry
