module

public import QINilpotent.PaperII.ShortTranslation.Bound

/-! Uniformly bounded horizontal displacement from a graded homomorphism implies convergence of every blow-down. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L V : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [LocallyCompactSpace G] {B : G ≃ G}
    {J K : ℝ≥0} {A : G →* G} {F : G → G} {C : ℝ}

theorem horizontal_limit (ha : LipschitzWith J A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) (x : G) :
    Tendsto (fun r : ℝ => H.horizontal.p (rescale D F 1 r x)) atTop (𝓝 (H.horizontal.p (A x))) := by
  obtain ⟨_,lift⟩ := H.hom_lift ha
  have zero : Tendsto (fun r : ℝ => r⁻¹*(‖H.horizontal.p (F 1)‖ + C)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_inv_atTop_zero.mul_const (‖H.horizontal.p (F 1)‖ + C)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ zero
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have eq : r⁻¹ • H.horizontal.p (A (D.δ r x)) = H.horizontal.p (A x) := by
    rw [H.hom_graded lift _ hr,H.horizontal.scale hr,inv_smul_smul₀ hr.ne']
  rw [rescale,H.generates.symm hr,H.horizontal.scale (inv_pos.mpr hr),one_mul,
    H.horizontal.add,H.horizontal.inv,← eq,← smul_sub,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr hr.le),add_sub_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr hr.le)
  rw [norm_neg]
  exact add_le_add le_rfl (close _)

theorem blowdown (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) :
    Tendsto (rescale D F 1) atTop (𝓝 (⇑A)) := by
  let S (x : G) := closedBall (1 : G) (K * dist x 1)
  have cp := isCompact_pi_infinite (show ∀ x, IsCompact (S x) from fun _ => compact_ball_one D _)
  have ht : ∀ᶠ r : ℝ in atTop, LipschitzWith K (rescale D F 1 r) :=
    (eventually_gt_atTop 0).mono fun _ hr => rescale_lip D hf 1 hr
  apply cp.tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [ht] with r h x
    have d := h.dist_le_mul x 1
    rw [rescale_one] at d
    exact mem_closedBall.mpr d
  intro u _ h
  let l := 𝓝 u ⊓ map (rescale D F 1) atTop
  have : l.NeBot := h
  have conv : Tendsto (id : (G → G) → (G → G)) l (𝓝 u) := tendsto_id.mono_left inf_le_left
  have flt : l ≤ map (rescale D F 1) atTop := inf_le_right
  have lip : LipschitzWith K u :=
    (isClosed_setOfPred_lipschitzWith K).mem_of_tendsto conv (flt ht)
  refine H.map_unique lip ha ?_ (fun x => ?_)
  · have one : Tendsto (fun v : G → G => v 1) l (𝓝 (1 : G)) := by
      apply tendsto_const_nhds.congr'
      apply flt
      rw [mem_map]
      exact Eventually.of_forall fun r => (rescale_one D F 1 r).symm
    rw [map_one]
    exact tendsto_nhds_unique ((tendsto_pi_nhds.mp conv) 1) one
  · have p : Tendsto (fun v : G → G => H.horizontal.p (v x)) (map (rescale D F 1) atTop)
        (𝓝 (H.horizontal.p (A x))) := tendsto_map'_iff.mpr (horizontal_limit H ha close x)
    exact tendsto_nhds_unique ((H.horizontal.cont.tendsto _).comp
      (tendsto_pi_nhds.mp conv x)) (p.mono_left flt)

end QINilpotent.PaperII.Short
