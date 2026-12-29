module

public import QINilpotent.PaperII.Cofactor.NullPreimage

/-! The image of a map bounded below in distance cannot lie in a proper
closed subgroup. This avoids any appeal to invariance of domain. -/
@[expose] public section
namespace QINilpotent.PaperII.Assignment
open Module Filter Topology Set Metric MeasureTheory Measure NNReal
open scoped ContDiff

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G] (D : Dilations G)

open scoped Pointwise

include D in
theorem subgroup_eq_top (T : Subgroup G) (hc : IsClosed (T : Set G)) {f : G → G} {K : ℝ≥0}
    (l : ∀ x y, dist x y ≤ (K : ℝ) * dist (f x) (f y)) (h : ∀ x, f x ∈ T) :
    T = ⊤ := by
  let μ : Measure G := haar
  have pos : 0 < μ (T : Set G) := by
    by_contra! hle
    have z := lower_piece_null D μ (F := f) (K := K) (U := univ)
      (fun x _ y _ => l x y) (le_antisymm hle bot_le)
    exact (isOpen_univ.measure_pos μ univ_nonempty).ne'
      (measure_mono_null (t := univ ∩ f ⁻¹' (T : Set G)) (fun x hx => ⟨hx,h x⟩) z)
  have nh := div_mem_nhds_one_of_haar_pos μ T hc.measurableSet pos
  have op : IsOpen (T : Set G) := by
    refine T.isOpen_of_mem_nhds (mem_of_superset nh ?_)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_div.mp hz
    exact T.div_mem hx hy
  exact Subgroup.coe_eq_univ.mp (IsClopen.eq_univ ⟨hc,op⟩ ⟨1,T.one_mem⟩)

end QINilpotent.PaperII.Assignment
