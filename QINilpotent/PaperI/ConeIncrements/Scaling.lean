module

public import QINilpotent.PaperI.ConeLines.First

/-! Scale one homogeneous coordinate of the displacement. Its normalised values are bounded for all radii and converge to zero at the origin. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII Filter Topology NNReal Metric

variable {G W : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Dilations G} {B : G → G}
    {p : G → W} {k : ℕ}

def relativeCoord (B : G → G) (p : G → W) (x : G) := p (x⁻¹ * B x)

omit [IsTopologicalGroup G] in
theorem scale_relativeCoord (b : Centred D B)
    (scale : ∀ r : ℝ, 0 < r → ∀ y, p (D.δ r y) = (r^k) • p y)
    (x : G) {r : ℝ} (h : 0 < r) :
    relativeCoord B p (D.δ r x) = (r^k) • p (x⁻¹ * rescale D B 1 r x) := by
  rw [← scale r h,map_mul,map_inv]
  simp [rescale,b.one,relativeCoord]

omit [NormedSpace ℝ W] in
theorem limit_relativeCoord (b : Centred D B) (c : Continuous p) (e : p 1 = 0)
    (x : G) : Tendsto (fun r => p (x⁻¹ * rescale D B 1 r x)) (𝓝[>] 0) (𝓝 0) := by
  have h := c.continuousAt.tendsto.comp ((b.lim x).const_mul x⁻¹)
  simpa only [id_eq,inv_mul_cancel,e,Function.comp_def] using h

omit [NormedSpace ℝ W] in
theorem bound_relativeCoord [IsIsometricSMul G G] [LocallyCompactSpace G]
    (b : Centred D B) (c : Continuous p) (x : G) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → ‖p (x⁻¹ * rescale D B 1 r x)‖ ≤ C := by
  obtain ⟨K,h⟩ := b.lip
  have q : Continuous (fun y => p (x⁻¹*y)) := c.comp (continuous_const.mul continuous_id)
  obtain ⟨C,j⟩ := (compact_ball_one D ((K : ℝ) * dist x 1)).exists_bound_of_continuousOn
    q.continuousOn
  refine ⟨C,fun r l => j _ ?_⟩
  have m := (rescale_lip D h 1 l).dist_le_mul x 1
  rwa [rescale_one,← mem_closedBall] at m

end QINilpotent.PaperI.Cones
