module

public import QINilpotent.PaperI.MovingLaw.Test

/-! Translation of a fixed compact test costs little, uniformly on bounded continuous functions. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {X L : Type*} [Group X] [MetricSpace X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart X L}
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsHaarMeasure μ]

variable [IsTopologicalGroup X] [IsMulRightInvariant μ]

theorem test_translate (χ : Kernel e) {g : ℕ → X} (hg : Tendsto g atTop (𝓝 1))
    {f : ℕ → X → ℝ} (hf : ∀ i, Continuous (f i)) {M : ℝ} (hm : ∀ i y, ‖f i y‖ ≤ M) :
    Tendsto (fun i => test μ χ (fun y => f i (y * g i)) - test μ χ (f i))
      atTop (𝓝 0) := by
  let F (i : ℕ) (y : X) := (χ.val y - χ.val (y * g i)) * f i (y * g i)
  have hc (i : ℕ) : Continuous (F i) :=
    ((test_cont χ).sub ((test_cont χ).comp (continuous_id'.mul continuous_const))).mul
      ((hf i).comp (continuous_id'.mul continuous_const))
  have eq (i : ℕ) : test μ χ (fun y => f i (y * g i)) - test μ χ (f i) = ∫ y, F i y ∂μ := by
    unfold test
    have left : Integrable (fun y => χ.val y * f i (y * g i)) μ :=
      test_integrable μ χ ((hf i).comp (continuous_id'.mul continuous_const))
    have right : Integrable (fun y => χ.val (y * g i) * f i (y * g i)) μ :=
      (measurePreserving_mul_right μ (g i)).integrable_comp_of_integrable
        (test_integrable μ χ (hf i))
    rw [← integral_mul_right_eq_self (fun y => χ.val y * f i y) (g i),
      ← integral_sub left right]
    simp only [F,sub_mul]
  let K := tsupport χ.val ∪ tsupport χ.val * (insert 1 (range g))⁻¹
  have hk : IsCompact K := (test_compact χ).union
    ((test_compact χ).mul hg.isCompact_insert_range.inv)
  obtain ⟨B,hB⟩ := (test_compact χ).exists_bound_of_continuous (test_cont χ)
  have bound (i : ℕ) (y : X) : ‖F i y‖ ≤ K.indicator (fun _ => (B+B)*M) y := by
    by_cases h : y ∈ K
    · unfold F
      rw [indicator_of_mem h,norm_mul]
      exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hB y) (hB _)))
        (hm i _) (norm_nonneg _) (add_nonneg ((norm_nonneg _).trans (hB y)) ((norm_nonneg _).trans (hB y)))
    · have h₀ : y ∉ tsupport χ.val := fun a => h (.inl a)
      have h₁ : y * g i ∉ tsupport χ.val := by
        intro a
        exact h (.inr ⟨_,a,(g i)⁻¹,by simp [Set.mem_inv],by group⟩)
      simp [F,indicator_of_notMem h,image_eq_zero_of_notMem_tsupport h₀,
        image_eq_zero_of_notMem_tsupport h₁]
  simp_rw [eq]
  rw [← integral_zero X ℝ (μ := μ)]
  refine tendsto_integral_of_dominated_convergence _ (fun i => (hc i).aestronglyMeasurable)
    ((integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne))
    (fun i => Eventually.of_forall (bound i)) (Eventually.of_forall fun y => ?_)
  have ht := ((test_cont χ).continuousAt.tendsto.comp
    (tendsto_const_nhds (x := y) |>.mul hg))
  have t : Tendsto (fun i => χ.val y - χ.val (y*g i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_one,sub_self] using
      (tendsto_const_nhds (x := χ.val y)).sub ht
  exact t.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (a := M) (Eventually.of_forall fun i => hm i _))

end QINilpotent.PaperI.Moving
