module

public import QINilpotent.PaperII.Polynomial.Ordinary
public import QINilpotent.PaperII.Carnot.Block
public import QINilpotent.PaperII.Differentiation.Vertical

/-! A pair of natural numbers records the homogeneity of a smooth
function. Adding the weight of a differentiated direction to the
second index avoids truncated subtraction, including at weight zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : L → Y} {a b j : ℕ}

def Scales (e : ExpChart G L) (D : Dilations G) (a b : ℕ) (p : L → Y) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ x, r^b • p (D.linear e r x) = r^a • p x

theorem shrink (e : ExpChart G L) (D : Dilations G) (x : L) :
    Tendsto (fun r : ℝ => D.linear e r x) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => D.δ r (e.exp x)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have d := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).mul_const (dist (e.exp x) 1)
    rw [zero_mul] at d
    refine d.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [id_eq,← D.scale (show 0 < r from hr),map_one]
  rw [← e.zero] at t
  have h := (e.exp.symm.continuous.tendsto _).comp t
  rw [e.exp.symm_apply_apply] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Stratified.log_scale (show 0 < r from hr) _ |>.trans
    (congrArg (D.linear e r) (e.exp.symm_apply_apply _))

theorem Scales.zero (h : Scales e D a b p) (hp : Continuous p) (lt : a < b) (x : L) :
    p x = 0 := by
  have l := (tendsto_id.mono_left nhdsWithin_le_nhds :
    Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).pow (b-a)
  have t := l.smul ((hp.tendsto _).comp (shrink e D x))
  rw [zero_pow (by omega : b-a ≠ 0),zero_smul] at t
  refine tendsto_nhds_unique tendsto_const_nhds (t.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have pos : 0 < r := hr
  apply smul_right_injective Y (by positivity : r^a ≠ 0)
  dsimp only [id_eq,Function.comp_apply]
  rw [smul_smul,← pow_add,Nat.add_sub_of_le lt.le,h r pos]

theorem Scales.deriv (h : Scales e D a b p) (hp : ContDiff ℝ ∞ p)
    {v : L} (hv : ∀ r : ℝ, 0 < r → D.linear e r v = r^(j+1) • v) :
    Scales e D a (b+(j+1)) (direction v p) := by
  intro r hr x
  have q := (hp.differentiable (by simp))
  have left := ((q _).hasFDerivAt.comp x (D.linear e r).hasFDerivAt).const_smul (r^b)
  have right := (q x).hasFDerivAt.const_smul (r^a)
  have eq := congrArg (fun T : L →L[ℝ] Y => T v)
    (left.unique (right.congr_of_eventuallyEq (Eventually.of_forall (h r hr))))
  simpa only [smul_apply,ContinuousLinearMap.comp_apply,hv r hr,map_smul,smul_smul,
    pow_add,direction] using! eq

end QINilpotent.PaperII.Weak
