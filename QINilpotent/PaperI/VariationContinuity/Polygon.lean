module

public import QINilpotent.PaperI.VariationContinuity.Segment

/-! Short polygons and all their initial segments lie in one compact set. A uniform derivative bound controls the whole polygon. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable [IsIsometricSMul G G]
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {F : G → Z} {d : G → V →L[ℝ] Z}
    (der : ∀ v, alongDeriv H.horizontal F v (fun x => d x v))

include der in
theorem polygon_estimate (hd : Continuous d) (x : G) :
    ∃ C : ℝ, 0 < C ∧ ∀ {y : G} {r : ℝ}, Polygon e i y r → r ≤ 1 →
      dist (F x) (F (x*y)) ≤ C*r := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨K,b⟩ := lift_bound H.horizontal
  have c : Continuous (fun z => d (x*z)) := hd.comp (continuous_const.mul continuous_id)
  obtain ⟨A,hA⟩ := (compact_ball_one D K).exists_bound_of_continuousOn c.continuousOn
  let C := max A 1
  have bound {y : G} {r : ℝ} (h : Polygon e i y r) (hr : r ≤ 1) : ‖d (x*y)‖ ≤ C := by
    have g := polygon_dist H b h
    rw [dist_comm] at g
    exact (hA y (mem_closedBall.mpr (g.trans (mul_le_of_le_one_right K.coe_nonneg hr)))).trans
      (le_max_left _ _)
  refine ⟨C,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro y r h
  induction h with
  | start => simp
  | @step y r h v ih =>
    intro hr
    rw [← mul_assoc,mul_add]
    refine (dist_triangle _ (F (x*y)) _).trans
      (add_le_add (ih ((le_add_of_nonneg_right (norm_nonneg _)).trans hr))
        (segment_bound H der _ v ?_))
    intro t ht
    rw [mul_assoc]
    refine bound (h.step (t • v)) (le_trans ?_ hr)
    rw [norm_smul,Real.norm_of_nonneg ht.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg v) ht.2)

end QINilpotent.PaperI.Geometry.Variation
