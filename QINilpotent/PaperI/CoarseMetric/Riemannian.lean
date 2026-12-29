module

public import QINilpotent.PaperI.CoarseMetric.Segments
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-! Subdivision follows from the definition of the Riemannian distance. A shortest path is unnecessary. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

open Bundle Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

include I in
theorem riemannian_subdivision : Subdivision M := by
  intro x y r s hr hs h
  by_cases hx : dist x y ≤ r
  · exact ⟨y,hx,by simpa using hs⟩
  have he : riemannianEDist I x y < ENNReal.ofReal (r+s) := by
    rw [← IsRiemannianManifold.out (I := I),edist_dist,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact h
  obtain ⟨γ,hx',hy',hg,hl⟩ := exists_lt_of_riemannianEDist_lt he
  have hc : ContinuousOn (fun t => dist x (γ t)) (Icc 0 1) :=
    fun t ht => continuousWithinAt_const.dist (hg.continuousOn t ht)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc zero_le_one hc
    (show r ∈ Icc (dist x (γ 0)) (dist x (γ 1)) from
      ⟨by simpa [hx'] using hr.le,by rw [hy']; exact (lt_of_not_ge hx).le⟩)
  change dist x (γ t) = r at eq
  refine ⟨γ t,eq.le,?_⟩
  have le : edist x (γ t) + edist (γ t) y ≤ pathELength I γ 0 1 := by
    rw [← pathELength_add ht.1 ht.2,IsRiemannianManifold.out (I := I),
      IsRiemannianManifold.out (I := I)]
    exact add_le_add
      (riemannianEDist_le_pathELength (hg.mono (Icc_subset_Icc le_rfl ht.2)) hx' rfl ht.1)
      (riemannianEDist_le_pathELength (hg.mono (Icc_subset_Icc ht.1 le_rfl)) rfl hy' ht.2)
  have he' := le.trans_lt hl
  rw [edist_dist,edist_dist,← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ENNReal.ofReal_lt_ofReal_iff (by positivity),eq] at he'
  exact lt_of_add_lt_add_left he'

end QINilpotent.PaperI.Scaling
