module

public import QINilpotent.PaperII.ShortBlowdown.Horizontal

/-! Uniform convergence on the sphere and linear control of inverse images of balls. -/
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

def ProperGrowth (F : G → G) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x, ∀ r : ℝ, 1 ≤ r → dist (F x) 1 ≤ r → dist x 1 ≤ C * r

omit [IsIsometricSMul G G] [IsTopologicalGroup G] in
theorem ProperGrowth.compact (g : ProperGrowth F) (D : Dilations G) (hf : Continuous F)
    {s : Set G} (hs : IsCompact s) : IsCompact (F ⁻¹' s) := by
  obtain ⟨C,_,bound⟩ := g
  obtain ⟨R,b⟩ := hs.isBounded.subset_closedBall 1
  apply (compact_ball_one D (C * max 1 R)).of_isClosed_subset (hs.isClosed.preimage hf)
  exact fun x hx => mem_closedBall.mpr <| bound x _ (le_max_left _ _)
    ((mem_closedBall.mp (b hx)).trans (le_max_right _ _))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem rescale_radius (D : Dilations G) (F : G → G) {r : ℝ} (p : 0 < r) (y : G) :
    r * dist (rescale D F 1 r y) 1 = dist (F (D.δ r y)) (F 1) := by
  rw [← D.scale p,rescale,MulEquiv.apply_symm_apply,map_one,one_mul,
    ← dist_mul_left (F 1),mul_inv_cancel_left,mul_one]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem joint_limit (hf : LipschitzWith K F)
    (lim : Tendsto (rescale D F 1) atTop (𝓝 (⇑A))) (y : G) :
    Tendsto (Function.uncurry (rescale D F 1)) (atTop ×ˢ 𝓝 y) (𝓝 (A y)) :=
  rescale_variable hf (tendsto_fst.eventually (eventually_gt_atTop 0))
    ((tendsto_pi_nhds.mp lim y).comp tendsto_fst) tendsto_snd

omit [IsTopologicalGroup G] in
theorem large_radius (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (inj : Function.Injective A) (lim : Tendsto (rescale D F 1) atTop (𝓝 (⇑A))) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ r : ℝ in atTop, ∀ x ∈ sphere (1 : G) 1, b ≤ dist (rescale D F 1 r x) 1 := by
  have cp : IsCompact (sphere (1 : G) 1) :=
    (compact_ball_one D 1).of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  obtain ⟨b,p,bound⟩ := cp.exists_forall_le'
    (ha.continuous.dist (continuous_const (y := 1))).continuousOn (a := 0) fun x hx =>
      dist_pos.mpr fun h => by
        have := mem_sphere.mp hx
        rw [inj (h.trans (map_one A).symm),dist_self] at this
        exact zero_ne_one this
  have uniform : TendstoLocallyUniformly (rescale D F 1) (⇑A) atTop := by
    refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun y => ?_
    have a := (ha.continuous.tendsto y).comp (tendsto_snd (f := atTop (α := ℝ)))
    exact (a.prodMk_nhds (joint_limit hf lim y)).mono_right (nhds_le_uniformity _)
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp uniform _ cp
  refine ⟨b/2,half_pos p,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos p)] with r hr x hx
  linarith [bound x hx,hr x hx,dist_triangle (A x) (rescale D F 1 r x) 1]

theorem growth (hf : LipschitzWith K F) (ha : LipschitzWith J A)
    (inj : Function.Injective A)
    (close : ∀ x, ‖H.horizontal.p (F x) - H.horizontal.p (A x)‖ ≤ C) :
    ProperGrowth F := by
  obtain ⟨b,p,event⟩ := large_radius hf ha inj (blowdown H hf ha close)
  obtain ⟨r,both⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and event)
  have pr := (both r le_rfl).1
  refine ⟨max r (b⁻¹*(1+dist 1 (F 1))),pr.trans_le (le_max_left _ _),fun x s hs hx => ?_⟩
  by_cases small : dist x 1 < r
  · exact small.le.trans ((le_max_left _ _).trans (le_mul_of_one_le_right
      (pr.le.trans (le_max_left _ _)) hs))
  have px := pr.trans_le (le_of_not_gt small)
  let y := (D.δ (dist x 1)).symm x
  have hy : y ∈ sphere (1 : G) 1 := by
    rw [mem_sphere,← mul_right_inj' px.ne',← D.scale px,MulEquiv.apply_symm_apply,map_one,mul_one]
  have low := mul_le_mul_of_nonneg_left ((both (dist x 1) (le_of_not_gt small)).2 y hy) px.le
  rw [rescale_radius D F px,MulEquiv.apply_symm_apply,mul_comm _ b] at low
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hs))
  rw [mul_assoc,le_inv_mul_iff₀ p]
  nlinarith [dist_triangle (F x) 1 (F 1),mul_le_mul_of_nonneg_left hs (dist_nonneg (x := (1:G)) (y := F 1))]

end QINilpotent.PaperII.Short
