module

public import QINilpotent.PaperI.NetCurve.Log

/-! The logarithmic cost of inserting one factor between two bounded factors. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

include H in
omit [FiniteDimensional ℝ V] in
theorem insert_log :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y z : G, dist x 1 ≤ 2 → dist y 1 ≤ 2 → dist z 1 ≤ 2 →
      dist (e.exp.symm (x*z*y)) (e.exp.symm (x*y)) ≤ B * ‖e.exp.symm z‖ := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have := proper D
  let S := e.exp.symm '' closedBall (1 : G) 2
  have hs : IsCompact S := (isCompact_closedBall _ _).image e.exp.symm.continuous
  let F := fun w : L × L × L => e.product (e.product (w.1,w.2.1),w.2.2)
  have s : ContDiff ℝ 1 F := by
    have d := H.smooth.of_le (m := 1) (by simp)
    exact d.comp ((d.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk contDiff_snd.snd)
  obtain ⟨B,hB⟩ := s.locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (hs.prod (hs.prod hs))
  have mem (x : G) (hx : dist x 1 ≤ 2) : e.exp.symm x ∈ S :=
    mem_image_of_mem _ (mem_closedBall.mpr hx)
  refine ⟨B,B.coe_nonneg,fun x y z hx hy hz => ?_⟩
  have hh := hB.dist_le_mul (e.exp.symm x,e.exp.symm z,e.exp.symm y)
    ⟨mem x hx,mem z hz,mem y hy⟩ (e.exp.symm x,e.exp.symm 1,e.exp.symm y)
      ⟨mem x hx,mem 1 (by simp),mem y hy⟩
  have eq : e.exp.symm 1 = 0 := by rw [← e.zero,e.exp.symm_apply_apply]
  simpa only [F,ExpChart.product,e.exp.apply_symm_apply,e.zero,mul_one,Prod.dist_eq,dist_self,eq,
    dist_zero_right,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)] using hh

end QINilpotent.PaperI.Geometry
