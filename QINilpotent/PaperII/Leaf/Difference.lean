module

public import QINilpotent.PaperII.Leaf.TestPair

/-! Move the translated faces onto a smooth test by Fubini.
Differentiation at scale zero gives the distributional equation. -/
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
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ]
open ContinuousLinearMap
open scoped Convolution

theorem scale_test (hu : ∀ i, Bounded (u i)) (b : balanced μ v u)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (r : ℝ) (hr : r ≠ 0) :
    (∑ j : Side d, orientation j * ∫ t, pair μ χ (u j.1) (r • offset v j t) ∂cube d) = 0 := by
  let F (j : Side d) (p : E × Box d) :=
    u j.1 (p.1 - r • offset v j p.2) * χ p.1
  have int (j : Side d) : Integrable (F j) (μ.prod (cube d)) := by
    obtain ⟨K,b⟩ := (hu j.1).bound
    have m : Measurable (fun p : E × Box d => u j.1 (p.1 - r • offset v j p.2)) :=
      (hu j.1).meas.comp (measurable_fst.sub
      ((measurable_const (a := r)).smul ((offset_cont v j).measurable.comp measurable_snd))
        (f := @Prod.fst E (Box d)))
    exact ((hc.continuous.integrable_of_hasCompactSupport hs (μ := μ)).comp_fst
      (cube d)).bdd_mul m.aestronglyMeasurable (c := K) (Eventually.of_forall fun _ => b _)
  have e (j) : (∫ t, pair μ χ (u j.1) (r • offset v j t) ∂cube d) =
      ∫ x, ∫ t, F j (x,t) ∂cube d ∂μ := (integral_integral_swap (int j)).symm
  simp_rw [e,← integral_const_mul (μ := μ)]
  rw [← integral_finsetSum _ (fun j _ => (int j).integral_prod_left.const_mul (orientation j))]
  apply integral_eq_zero_of_ae
  filter_upwards [b (-r) (neg_ne_zero.mpr hr)] with x hx
  simp only [neg_smul,← sub_eq_add_neg,integral_const_mul] at hx
  simp only [F,integral_mul_const,← mul_assoc,← Finset.sum_mul,hx,zero_mul,Pi.zero_apply]

theorem balanced_weak (hu : ∀ i, Bounded (u i)) (b : balanced μ v u)
    (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    (∑ i, sign i * ∫ x, u i x * fderiv ℝ χ x (v i) ∂μ) = 0 := by
  have t := scale_sum (u := fun i => pair μ χ (u i))
    (fun i => pair_smooth (hu i) hc hs) v (scale_test hu b hc hs)
  simpa only [pair_diff (hu _) hc hs] using t

end QINilpotent.PaperII.Leaf
