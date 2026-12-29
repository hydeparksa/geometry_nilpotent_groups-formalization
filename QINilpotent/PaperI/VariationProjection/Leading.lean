module

public import QINilpotent.PaperI.VariationProjection.Scale

/-! Below weight two the coefficient decays. Above weight two the tensor already vanishes. This identifies the limit on every free triple. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable (U : Substitution H)
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {a b d : ℚ} {x y z : V}
variable (hq : Realises H τ q) (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n)
    (large : Tendsto t atTop atTop)
omit [FiniteDimensional ℝ V]
include hq hr ht large

theorem homogeneous (hx : x ∈ f.layer a) (hy : y ∈ f.layer b) (hz : z ∈ f.layer d) :
    Tendsto (fun n => project U f q (r n) (t n) (H.tensor.T x y z)) atTop
      (𝓝 (f.leading.T x y z)) := by
  simp only [fun n => project_layers U f q hq (hr n) (ht n) hx hy hz,f.leading_layers hx hy hz]
  rcases lt_trichotomy (a+b+d) 2 with h|h|h
  · rw [ite_eq_right h.ne]
    have hp : (0:ℝ) < 2 - ((a+b+d:ℚ):ℝ) := sub_pos.mpr (by exact_mod_cast h)
    have g := ((tendsto_rpow_neg_atTop hp).comp large).smul (tendsto_const_nhds (x := τ.T x y z))
    simpa only [Function.comp_def,neg_sub,zero_smul] using g
  · simp [h]
  · simp [f.above_two hx hy hz h]

theorem projected [Fintype ι] (x y z : V) :
    Tendsto (fun n => project U f q (r n) (t n) (H.tensor.T x y z)) atTop
      (𝓝 (f.leading.T x y z)) := by
  rw [← f.e.sum_repr x,← f.e.sum_repr y,← f.e.sum_repr z]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  refine tendsto_finsetSum _ fun i _ => Tendsto.const_smul
    (tendsto_finsetSum _ fun j _ => Tendsto.const_smul
      (tendsto_finsetSum _ fun k _ => ?_) _) _
  exact (homogeneous U f q hq hr ht large (f.in_layer (i := k) rfl)
    (f.in_layer (i := j) rfl) (f.in_layer (i := i) rfl)).const_smul _

end QINilpotent.PaperI.Geometry.Variation
