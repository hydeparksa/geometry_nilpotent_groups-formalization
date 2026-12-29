module

public import QINilpotent.PaperII.Leaf.Tests

/-! The positive and negative image measures of the oriented
faces. Testing against the countable family suffices for every bounded
Borel coefficient on the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W ι : Type*} [MeasurableSpace E] {ν : Measure E}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] [Fintype ι]
    {F : ι → E → W} {c : ι → E → ℝ} {a : W → ℝ} {M : ℝ}

noncomputable def imageMeasure (ν : Measure E) (f : E → W) (u : E → ℝ) :=
  (ν.withDensity (fun x => ENNReal.ofReal (u x))).map f

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem image_finite (f : E → W) {u : E → ℝ} (iu : Integrable u ν) :
    IsFiniteMeasure (imageMeasure ν f u) := by
  have := isFiniteMeasure_withDensity iu.lintegral_lt_top.ne
  unfold imageMeasure
  infer_instance

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem positive (mf : ∀ i, Measurable (F i)) (mc : ∀ i, Measurable (c i))
    (ic : ∀ i, Integrable (c i) ν) (ma : Measurable a) (bd : ∀ y, ‖a y‖ ≤ M) :
    (∫ y, a y ∂∑ i, imageMeasure ν (F i) (c i)) =
      ∑ i, ∫ x, a (F i x) * max (c i x) 0 ∂ν := by
  have : ∀ i, IsFiniteMeasure (imageMeasure ν (F i) (c i)) :=
    fun i => image_finite _ (ic i)
  rw [integral_finsetSum_measure (fun i _ =>
    Integrable.of_bound ma.aestronglyMeasurable M (Eventually.of_forall bd))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [imageMeasure,integral_map (mf i).aemeasurable ma.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (mc i).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal',smul_eq_mul,mul_comm]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [BorelSpace W] in
theorem image_eq_iff (mf : ∀ i, Measurable (F i)) (mc : ∀ i, Measurable (c i))
    (ic : ∀ i, Integrable (c i) ν) (ma : Measurable a) (bd : ∀ y, ‖a y‖ ≤ M) :
    ((∫ y, a y ∂∑ i, imageMeasure ν (F i) (c i)) =
     (∫ y, a y ∂∑ i, imageMeasure ν (F i) (-c i))) ↔
      (∑ i, ∫ x, a (F i x) * c i x ∂ν) = 0 := by
  rw [positive mf mc ic ma bd,positive mf (c := fun i => -c i)
    (fun i => (mc i).neg) (fun i => (ic i).neg) ma bd,← sub_eq_zero,← Finset.sum_sub_distrib]
  refine Eq.to_iff (congrArg (· = (0:ℝ)) (Finset.sum_congr rfl fun i _ => ?_))
  have b : AEStronglyMeasurable (fun x => a (F i x)) ν := (ma.comp (mf i)).aestronglyMeasurable
  have t := Eventually.of_forall (f := ae ν) fun x => bd (F i x)
  rw [← integral_sub ((ic i).pos_part.bdd_mul b t) ((ic i).neg.pos_part.bdd_mul b t)]
  simp_rw [Pi.neg_apply,← mul_sub,max_zero_sub_max_neg_zero_eq_self]

theorem borel_tests (mf : ∀ i, Measurable (F i)) (mc : ∀ i, Measurable (c i))
    (ic : ∀ i, Integrable (c i) ν)
    (z : ∀ j, (∑ i, ∫ x, test j (F i x) * c i x ∂ν) = 0)
    (ma : Measurable a) (bd : ∀ y, ‖a y‖ ≤ M) :
    (∑ i, ∫ x, a (F i x) * c i x ∂ν) = 0 := by
  have : ∀ i, IsFiniteMeasure (imageMeasure ν (F i) (c i)) :=
    fun i => image_finite _ (ic i)
  have : ∀ i, IsFiniteMeasure (imageMeasure ν (F i) (-c i)) :=
    fun i => image_finite _ (ic i).neg
  apply (image_eq_iff mf mc ic ma bd).mp
  have eq : ∑ i, imageMeasure ν (F i) (c i) = ∑ i, imageMeasure ν (F i) (-c i) :=
    test_ext fun j => (image_eq_iff mf mc ic (test_smooth j).continuous.measurable
      (test_bound j)).mpr (z j)
  rw [eq]

end QINilpotent.PaperII.Leaf
