module

public import QINilpotent.PaperII.Leaf.Balance

/-! Differentiate a face integral in the scale at zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}
open Forms
variable {m : ℕ} {a χ : E → ℝ} {M : ℝ} {u : Fin (d+1) → E → ℝ}

theorem scale_derivative (ha : ContDiff ℝ ∞ a) {p : Box m → E} (hp : Continuous p) :
    HasDerivAt (fun r : ℝ => ∫ t, a (r • p t) ∂cube m)
      (∫ t, fderiv ℝ a 0 (p t) ∂cube m) 0 := by
  let F (r : ℝ) (t : Box m) := a (r • p t)
  let D (r : ℝ) (t : Box m) := fderiv ℝ a (r • p t) (p t)
  have hc : Continuous (Function.uncurry D) :=
    ((ha.continuous_fderiv (by simp)).comp
      (continuous_fst.smul (hp.comp continuous_snd))).clm_apply (hp.comp continuous_snd)
  obtain ⟨K,b⟩ := ((isCompact_closedBall (0:ℝ) 1).prod
    (isCompact_Icc (a := (0 : Box m)) (b := 1))).exists_bound_of_continuousOn hc.continuousOn
  have i : Integrable (F 0) (cube m) := by
    simp [F]
  have j := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (closedBall_mem_nhds _ zero_lt_one) (Eventually.of_forall fun r =>
      (ha.continuous.comp ((continuous_const (y := r)).smul hp)).aestronglyMeasurable) i
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (bound := fun _ => K) ?_ (integrable_const _) ?_
  · simpa only [D,zero_smul] using! j.2
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Box m)))
      (measurableSet_Icc (a := 0) (b := 1))] with t ht using fun r hr => b (r,t) ⟨hr,ht⟩
  filter_upwards with t
  intro r _
  have s : HasDerivAt (fun r : ℝ => r • p t) (p t) r := by
    simpa using! (hasDerivAt_id' r).smul_const (p t)
  exact ((ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r s)

theorem scale_sum (hu : ∀ i, ContDiff ℝ ∞ (u i)) (v : Fin (d+1) → E)
    (b : ∀ r : ℝ, r ≠ 0 → (∑ j : Side d,
      orientation j * ∫ t, u j.1 (r • offset v j t) ∂cube d) = 0) :
    (∑ i, sign i * fderiv ℝ (u i) 0 (v i)) = 0 := by
  let I (r : ℝ) := ∑ j : Side d, orientation j * ∫ t, u j.1 (r • offset v j t) ∂cube d
  have e : I = fun _ => 0 := by
    funext r
    by_cases h : r = 0
    · subst r
      simp [I,Fintype.sum_prod_type,orientation]
    exact b _ h
  have dt : HasDerivAt I (∑ j : Side d, orientation j *
      ∫ t, fderiv ℝ (u j.1) 0 (offset v j t) ∂cube d) 0 :=
    HasDerivAt.fun_sum (A := fun j r => orientation j *
      ∫ t, u j.1 (r • offset v j t) ∂cube d)
      (fun j _ => (scale_derivative (hu _) (offset_cont v j)).const_mul _)
  rw [e] at dt
  refine Eq.trans ?_ (dt.unique (hasDerivAt_const _ _))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (b : Bool) : Integrable (fun t => fderiv ℝ (u i) 0 (offset v (i,b) t)) (cube d) :=
    ((fderiv ℝ (u i) 0).continuous.comp
      (offset_cont v (i,b))).continuousOn.integrableOn_compact isCompact_Icc
  rw [Fintype.sum_bool]
  simp only [orientation,ite_true,Bool.false_eq_true,ite_false,neg_mul,← sub_eq_add_neg,
    ← mul_sub]
  rw [← integral_sub (hi true) (hi false)]
  simp_rw [← map_sub,shift]
  simp

end QINilpotent.PaperII.Leaf
