module

public import QINilpotent.PaperII.Leaf.Pull

/-! Almost every translate of a parametrised cube sees only
a null set of bad parameters. Bound the smooth images and derivatives
on one such cube uniformly in the approximation index. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable [FiniteDimensional ℝ W] {θ : W → Form W d} {f : E → W} {k : ℝ≥0}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ] {m : ℕ} {u : Box m → E}

theorem slice {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {p : E → Prop} (hp : ∀ᵐ x ∂μ, p x) {u : X → E} (hu : Measurable u) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, p (x + u t) := by
  obtain ⟨N,sub,m,n⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have t : ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, x + u t ∉ N := by
    refine (Measure.ae_ae_comm (m.compl.preimage
      (measurable_fst.add (hu.comp measurable_snd)))).mpr ?_
    filter_upwards with t
    exact (measurePreserving_add_right μ (u t)).quasiMeasurePreserving.ae
      (show ∀ᵐ y ∂μ, y ∉ N from ae_iff.mpr (by simpa using n))
  exact t.mono fun _ h => h.mono fun _ a => by_contra fun b => a (sub b)

theorem close_avg (hf : LipschitzWith k f) (n : ℕ) (x : E) :
    dist (smoothen μ f n x) (f x) ≤ k := by
  apply ContDiffBump.dist_normed_convolution_le hf.continuous.aestronglyMeasurable
  intro y hy
  refine (hf.dist_le_mul y x).trans (mul_le_of_le_one_right k.coe_nonneg ?_)
  exact (mem_ball.mp hy).le.trans (one_div_le_one_div_of_le (by norm_num)
    (show (1:ℝ) ≤ n+1 by simp) |>.trans (by norm_num))

theorem sample_bound (hf : LipschitzWith k f) (hu : Continuous u) (x : E)
    {q : W × (E →L[ℝ] W) → ℝ} (hq : Continuous q) :
    ∃ M : ℝ, ∀ n : ℕ, ∀ᵐ t ∂cube m,
      ‖q (smoothen μ f n (x+u t),fderiv ℝ (smoothen μ f n) (x+u t))‖ ≤ M := by
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0 : Box m)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous.comp ((continuous_const (y := x)).add hu)).continuousOn
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0 : W) (k+R)).prod
    (isCompact_closedBall (0 : E →L[ℝ] W) k)).exists_bound_of_continuousOn hq.continuousOn
  refine ⟨M,fun n => ?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Box m)))
    (measurableSet_Icc (a := 0) (b := 1))] with t ht
  apply hM
  simp only [mem_prod,mem_closedBall,dist_zero_right]
  refine ⟨?_,smoothen_bound hf n _⟩
  rw [← dist_zero_right]
  refine (dist_triangle _ (f (x+u t)) 0).trans ?_
  rw [dist_zero_right]
  exact add_le_add (close_avg hf n _) (hR t ht)

theorem sample_limit (hf : LipschitzWith k f) (hu : Continuous u)
    {q : W × (E →L[ℝ] W) → ℝ} (hq : Continuous q) :
    ∀ᵐ x ∂μ, Tendsto (fun n => ∫ t, q
        (smoothen μ f n (x+u t),fderiv ℝ (smoothen μ f n) (x+u t)) ∂cube m)
      atTop (𝓝 (∫ t, q (f (x+u t),fderiv ℝ f (x+u t)) ∂cube m)) := by
  filter_upwards [slice (ν := cube m) (smoothen_diff (μ := μ) hf) hu.measurable] with x hx
  obtain ⟨M,hM⟩ := sample_bound (μ := μ) hf hu x hq
  refine tendsto_integral_of_dominated_convergence (fun _ => M) ?_ (integrable_const _) hM ?_
  · intro n
    have d : ContDiff ℝ ∞ (smoothen μ f n) := avg_smooth hf.continuous
    have c := (continuous_const (y := x)).add hu
    exact (hq.comp ((d.continuous.comp c).prodMk
      ((d.continuous_fderiv (by simp)).comp c))).aestronglyMeasurable
  filter_upwards [hx] with t ht
  exact hq.continuousAt.tendsto.comp
    ((smoothen_limit hf.continuous (x+u t)).prodMk_nhds ht)

end QINilpotent.PaperII.Leaf
