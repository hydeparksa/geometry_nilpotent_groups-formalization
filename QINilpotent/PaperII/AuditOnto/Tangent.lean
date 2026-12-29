module

public import QINilpotent.PaperII.Degree.Tangent
public import QINilpotent.PaperII.Flow.Proper

/-! Surjectivity of the Pansu differential of a bilipschitz embedding follows from equal dimension, without using an inverse map. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]
    {K J : ℝ≥0} {F : G → G} {x : G} {A : G →* G}

omit [IsTopologicalGroup G] in
theorem scaled_lower (D : Dilations G) (a : AntilipschitzWith J F)
    (x : G) {r : ℝ} (p : 0 < r) : AntilipschitzWith J (rescale D F x r) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  rw [← mul_le_mul_iff_right₀ p,← D.scale p,mul_left_comm r,← D.scale p]
  simp only [rescale,MulEquiv.apply_symm_apply,dist_mul_left]
  simpa only [dist_mul_left] using a.le_mul_dist (x * D.δ r u) (x * D.δ r v)

omit [IsTopologicalGroup G] in
theorem tangent_lower (a : AntilipschitzWith J F)
    (t : limitAt D F x A) : AntilipschitzWith J A := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (((t u).dist (t v)).const_mul (J:ℝ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (scaled_lower D a x hr).le_mul_dist u v

omit [IsIsometricSMul G G] [IsTopologicalGroup G] in
theorem bijective_hom (e : ExpChart G L) (a : AntilipschitzWith J A)
    (h : Continuous A) : Function.Bijective A := by
  have inj : Function.Injective (e.logHom e A h).toLinearMap := by
    intro x y he
    apply e.exp.injective
    apply a.injective
    rw [← e.exp_logHom e A h,← e.exp_logHom e A h]
    exact congrArg e.exp he
  refine ⟨a.injective,fun y => ?_⟩
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp inj (e.exp.symm y)
  exact ⟨e.exp z, (e.exp_logHom e A h z).symm.trans
    ((congrArg e.exp hz).trans (e.exp.apply_symm_apply _))⟩

end QINilpotent.PaperII.Audit
