module

public import QINilpotent.PaperI.AmbientCone.View

/-! Every family of bounded rescaled norm has a unique limit along the chosen ultrafilter. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {I : Type*} {l : Ultrafilter I} {t : I → ℝ} (ht : Tendsto t (l : Filter I) (𝓝[>] 0))
    {u v : I → G} {x y : L}
variable {P}

include ht

theorem views_of_bound {R : ℝ} (h : ∀ᶠ j in (l : Filter I), t j * extent P (u j) ≤ R) :
    ∃ x, Views P (l : Filter I) t u x := by
  let f (j : I) := P.dil (t j) (e.exp.symm (u j))
  have hh : ∀ᶠ j in (l : Filter I), gauge P (f j) ≤ R := by
    filter_upwards [h,ht.eventually self_mem_nhdsWithin] with j hj hs
    exact (gauge_dil P (show 0 < t j from hs) _).le.trans hj
  obtain ⟨x,_,hx⟩ := (gauge_compact P R).ultrafilter_le_nhds' (l.map f) hh
  exact ⟨x,hx⟩

theorem Views.bound (h : Views P (l : Filter I) t u x) :
    ∀ᶠ j in (l : Filter I), t j * extent P (u j) ≤ Geometry.gauge P x + 1 :=
  (h.gauge ht).eventually (ge_mem_nhds (lt_add_one _))

omit ht [FiniteDimensional ℝ L] in
theorem Views.unique {f : Filter I} [f.NeBot] (h : Views P f t u x) (k : Views P f t u y) :
    x = y := tendsto_nhds_unique h k

end QINilpotent.PaperI.Geometry
