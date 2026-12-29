module

public import QINilpotent.PaperII.Swept.Exceptional

/-! At a regular point the inverse of the tangent homomorphism
undoes the blow-ups locally uniformly. Only the linear inverse
in exponential coordinates is needed. -/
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

omit [FiniteDimensional ℝ V] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [IsTopologicalGroup G] in
theorem undo (m : limitAt D F x A) (c : Continuous A) (j : signed e D F x ≠ 0) :
    ∃ B : G → G, Continuous B ∧ ∀ z, B (A z) = z := by
  let L' := (pansu e D F x).toLinearMap.equivOfDetNeZero j
  refine ⟨e.exp ∘ L'.symm ∘ e.exp.symm,e.exp.continuous.comp
    (L'.symm.toLinearMap.continuous_of_finiteDimensional.comp e.exp.symm.continuous),?_⟩
  intro z
  have t : e.exp.symm (A z) = L' (e.exp.symm z) := by
    change _ = pansu e D F x (e.exp.symm z)
    rw [m.pansu_eq c,e.logHom_apply,e.exp.apply_symm_apply]
  simp only [Function.comp_apply,t,L'.symm_apply_apply,e.exp.apply_symm_apply]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem converge (m : limitAt D F x A) (l : LocallyLipschitz F)
    {B : G → G} (c : Continuous B) (d : ∀ z, B (A z) = z) :
    TendstoLocallyUniformly (fun r => B ∘ PaperII.rescale D F x r) id (𝓝[>] 0) := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  have t := (c.tendsto (A z)).comp
    (rescale_variable_local l tendsto_fst ((m z).comp tendsto_fst) tendsto_snd)
  rw [d] at t
  exact (tendsto_snd.prodMk_nhds t).mono_right (nhds_le_uniformity _)

omit [FiniteDimensional ℝ V] [IsTopologicalGroup G] in
theorem estimate (m : limitAt D F x A) (c : Continuous A) (j : signed e D F x ≠ 0)
    (l : LocallyLipschitz F) (R : ℝ) (p : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ closedBall (1:G) R, ∀ w,
      PaperII.rescale D F x r z = A w → dist z w < ε := by
  obtain ⟨B,h,d⟩ := undo m c j
  have u := tendstoLocallyUniformly_iff_forall_isCompact.mp (converge m l h d)
    _ (compact_ball_one D R)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u _ p] with r k z a w t
  simpa only [id_eq,Function.comp_apply,t,d] using k z a

end QINilpotent.PaperII.Crossing
