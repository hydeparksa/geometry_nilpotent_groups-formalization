module

public import QINilpotent.PaperII.Crossing.Inverse

/-! A preimage of a short horizontal increment is within a
sublinear error of the predicted horizontal increment. The
estimate is uniform over all preimages in a centred window. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {y : V} {A : G →* G} {R δ ε : ℝ}

omit [FiniteDimensional ℝ V] in
theorem line (H : Stratified e D i c) (l : LocallyLipschitz F)
    (m : limitAt D F x A) (b : Continuous A) (p : H.pansuBlock F x y = v) (r : ℝ) :
    A (H.horizontal.lift (r • y)) = H.horizontal.lift (r • v) := by
  change A (e.exp (i (r • y))) = e.exp (i (r • v))
  rw [← e.exp_logHom e A b,← m.pansu_eq b,← H.block_incl l,map_smul,p]

omit [FiniteDimensional ℝ V] in
theorem approximate (H : Stratified e D i c) (l : LocallyLipschitz F)
    (m : pansuAt D F x) (j : signed e D F x ≠ 0) (k : Fits F U W x)
    (p : H.pansuBlock F x y = v) (a : 0 < ε) :
    ∀ᶠ r in 𝓝[≠] (0:ℝ), ∀ z ∈ U, F z = path H.horizontal (F x) v r →
      dist z (path H.horizontal x y r) < |r| * ε := by
  obtain ⟨A,u,b⟩ := m
  obtain ⟨M,h⟩ := k.controls
  obtain ⟨C,c⟩ := path_lip H.horizontal (F x) v
  have t := estimate u b j l (|M| * C) a
  filter_upwards [tendsto_abs_nhdsNE_zero.eventually t,self_mem_nhdsWithin] with r d n z hz f
  have hr : 0 < |r| := abs_pos.mpr n
  let Z := (D.δ |r|).symm (x⁻¹ * z)
  have eZ : x * D.δ |r| Z = z := by simp [Z]
  have bd : Z ∈ closedBall (1:G) (|M| * C) := by
    rw [mem_closedBall,← mul_le_mul_iff_right₀ hr,← dist_zoom D x Z hr,eZ]
    have w := c.dist_le_mul r 0
    rw [← f,line_zero,Real.dist_eq,sub_zero] at w
    refine (h z hz).trans ((mul_le_mul_of_nonneg_right (le_abs_self M) dist_nonneg).trans
      ((mul_le_mul_of_nonneg_left w (abs_nonneg M)).trans_eq ?_))
    ring
  let Q := H.horizontal.lift ((|r|⁻¹ * r) • y)
  have eq (w : V) :
      D.δ |r| (H.horizontal.lift ((|r|⁻¹ * r) • w)) = H.horizontal.lift (r • w) := by
    rw [Horizontal.lift,H.horizontal.dilate hr,smul_smul,mul_inv_cancel_left₀ hr.ne']
    rfl
  have bZ : PaperII.rescale D F x |r| Z = A Q := by
    apply (D.δ |r|).injective
    simp only [PaperII.rescale,MulEquiv.apply_symm_apply,eZ,f,path,inv_mul_cancel_left,
      Q,line H l u b p,eq]
  have eQ : x * D.δ |r| Q = path H.horizontal x y r := congrArg (x * ·) (eq y)
  rw [← eZ,← eQ,dist_mul_left,D.scale hr]
  exact mul_lt_mul_of_pos_left (d Z bd Q bZ) hr

end QINilpotent.PaperII.Crossing
