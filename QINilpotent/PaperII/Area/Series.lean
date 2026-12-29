module

public import QINilpotent.PaperII.Area.Fibre

/-! The integral of the absolute value on every patch is bounded
by its source integral. Disjointness in the source thus gives an
absolutely integrable sum on the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {F : G → G} {r b : G → ℝ} {K A U W : Set G} {y x : G} {M : ℝ}
variable {ι : Type*} [Countable ι] [Nonempty G] {K : ι → Set G}
    (q : ∀ i, Patch μ F r (K i))

omit [MetricSpace G] [BorelSpace G] [Nonempty G] in
theorem series {f : ι → G → ℝ} (m : ∀ i, Measurable (f i)) (l : ∀ i, Integrable (f i) μ)
    (s : Summable fun i => ∫ y, ‖f i y‖ ∂μ) : Integrable (fun y => ∑' i, f i y) μ := by
  refine ⟨(Measurable.tsum m).aestronglyMeasurable,?_⟩
  have b := lintegral_mono (μ := μ)
    (fun y => eNorm_tsum_le_tsum_eNorm (f := fun i => f i y))
  refine lt_of_le_of_lt b ?_
  rw [lintegral_tsum (fun i => (m i).eNorm.aemeasurable)]
  simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_eNorm (l i)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) s]
  exact ENNReal.ofReal_lt_top

theorem sum [IsFiniteMeasureOnCompacts μ] (u : Continuous F)
    (m : MeasurableSet A) (v : Measurable b) (h : ∀ x ∈ A, ‖b x‖ ≤ M)
    (l : IntegrableOn r A μ) (sub : ∀ i, K i ⊆ A) (ds : Pairwise (Function.onFun Disjoint K))
    (cover : ∀ᵐ x ∂μ, x ∈ A → ∃ i, x ∈ K i) :
    Integrable (fun y => ∑' i, (q i).weight b y) μ ∧
    (∫ x in A, b x * r x ∂μ) = ∫ y, ∑' i, (q i).weight b y ∂μ := by
  have e : A =ᵐ[μ] ⋃ i, K i := by
    filter_upwards [cover] with x p
    exact ⟨fun z => mem_iUnion.mpr (p z),fun z => iUnion_subset sub z⟩
  have t : IntegrableOn (fun x => b x * r x) A μ :=
    Integrable.bdd_mul l v.aestronglyMeasurable
      ((ae_restrict_mem m).mono fun x a => h x a)
  have w := t.mono_set (iUnion_subset sub)
  have d (i) := (q i).compact.measurableSet
  have bd (i) (x) (p : x ∈ K i) := h _ (sub i p)
  have z := Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun i => (q i).norm u v (bd i)) (hasSum_integral_iUnion d ds w.norm).summable
  have a (i) := (q i).integrable u v (bd i)
  refine ⟨series (fun i => (q i).measurable u v) a z,?_⟩
  rw [setIntegral_congr_set e,integral_iUnion d ds w,
    ← integral_tsum_of_summable_integral_norm a z]
  exact tsum_congr fun i => ((q i).integral u v (bd i)).symm

end QINilpotent.PaperII.Area
