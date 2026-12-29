module

public import QINilpotent.PaperII.RowLeaves.Translate

/-! At scales tending to infinity the same bounded rescaled
increment can be taken from either of two fixed base points.
Compactness gives uniformity in the increment. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem shrink (D : Dilations G) (g : G) :
    Tendsto (fun r : ℝ => D.δ r g) (𝓝[>] 0) (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have p : Tendsto (fun r : ℝ => r * dist g 1) (𝓝[>] 0) (𝓝 0) := by
    simpa using! t.mul_const (dist g 1)
  apply p.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simpa only [map_one] using (D.scale hr g 1).symm

theorem close (D : Dilations G) {z : ℝ → G} {R : ℝ}
    (b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (z r) ∈ closedBall 1 R) (g h : G) :
    Tendsto (fun r => r * dist (g * z r) (h * z r)) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have c : IsOpen {p : (G × G) × G | dist (p.1.1 * p.2) (p.1.2 * p.2) < ε} :=
    isOpen_lt ((continuous_fst.fst.mul continuous_snd).dist
      (continuous_fst.snd.mul continuous_snd)) continuous_const
  obtain ⟨U,W,o,_,m,w,t⟩ := generalized_tube_lemma (isCompact_singleton (x := ((1:G),(1:G))))
    (compact_ball_one D R) c (by rintro ⟨a,y⟩ ⟨rfl,_⟩; simpa using he)
  have a := (shrink D g).prodMk_nhds (shrink D h)
  filter_upwards [self_mem_nhdsWithin,b,a (o.mem_nhds (m rfl))] with r hr k u
  rw [← D.scale hr,map_mul,map_mul,Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact t (show ((D.δ r g,D.δ r h),D.δ r (z r)) ∈ U ×ˢ W from ⟨u,w k⟩)

theorem transfer (D : Dilations G) {z : ℝ → G} {R : ℝ}
    (b : ∀ᶠ r in 𝓝[>] (0:ℝ), D.δ r (z r) ∈ closedBall 1 R) (g h : G)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : G → V}
    {k : ℝ≥0} (l : LipschitzWith k f) {v : V}
    (a : ∀ᶠ r in 𝓝[>] (0:ℝ), r • (f (g * z r) - f g) = v) :
    Tendsto (fun r => r • (f (h * z r) - f h)) (𝓝[>] 0) (𝓝 v) := by
  have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have q : Tendsto (fun r => r • (f (h * z r) - f (g * z r))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have w := (close D b h g).const_mul (k : ℝ)
    rw [mul_zero] at w
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w
      (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (le_of_lt hr),← dist_eq_norm,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (l.dist_le_mul _ _) (le_of_lt hr)
  have w := (q.add (t.smul_const (f g - f h))).add_const v
  rw [zero_smul,zero_add,zero_add] at w
  apply w.congr'
  filter_upwards [a] with r hr
  rw [← hr,← smul_add,← smul_add]
  congr 1
  abel

end QINilpotent.PaperII.RowLeaves
