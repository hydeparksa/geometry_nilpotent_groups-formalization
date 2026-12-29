module

public import QINilpotent.PaperII.Degree.Tangent
public import QINilpotent.PaperI.AmbientCone.Metric

/-! The lower Lipschitz bound persists under rescaling and at every tangent, without assuming surjectivity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology MeasureTheory Measure Metric PaperII.Degree PaperII.Weak
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {x : G} {A F : G → G} {K J : ℝ≥0}
    (hf : LipschitzWith K F) (hi : AntilipschitzWith J F)

include hi
omit [IsTopologicalGroup G]

theorem rescale_lower (D : Dilations G) (x : G) {r : ℝ} (hr : 0 < r) :
    AntilipschitzWith J (PaperII.rescale D F x r) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  rw [← mul_le_mul_iff_right₀ hr,← D.scale hr,mul_left_comm r,← D.scale hr]
  simp only [PaperII.rescale,MulEquiv.apply_symm_apply,dist_mul_left]
  simpa only [dist_mul_left] using hi.le_mul_dist (x * D.δ r u) (x * D.δ r v)

theorem tangent_lower (h : limitAt D F x A) : AntilipschitzWith J A := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (((h u).dist (h v)).const_mul (J:ℝ))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (rescale_lower hi D x (show 0 < r from hr)).le_mul_dist u v

theorem tangent_bijective {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (e : ExpChart G L) {A : G →* G} (h : limitAt D F x A)
    (ha : Continuous A) : Function.Bijective A := by
  have inj := (tangent_lower hi h).injective
  have hj : Function.Injective (e.logHom e A ha) := fun x y he =>
    e.exp.injective <| inj (by simpa only [e.exp_logHom] using congrArg e.exp he)
  have onto := LinearMap.surjective_of_injective hj
  refine ⟨inj,fun y => ?_⟩
  obtain ⟨x,hx⟩ := onto (e.exp.symm y)
  change e.logHom e A ha x = e.exp.symm y at hx
  exact ⟨e.exp x,by rw [← e.exp_logHom e A ha,hx,e.exp.apply_symm_apply]⟩

end QINilpotent.PaperI.Geometry
