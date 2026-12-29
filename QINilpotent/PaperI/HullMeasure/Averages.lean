module

public import QINilpotent.PaperI.HullMeasure.Stabilizer

/-! Averages of probabilities along a cyclic orbit. The two boundary terms disappear when tested by a continuous function. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Metric

variable {G Ω : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]

namespace Motion
variable (T : Motion G Ω)

noncomputable def average (u : ℕ → ProbabilityMeasure Ω) (n : ℕ) : ProbabilityMeasure Ω :=
  ⟨((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) •
    ∑ i ∈ Finset.range (n+1), (u i : Measure Ω), by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    have hn : (↑(n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    convert ENNReal.inv_mul_cancel hn (ENNReal.natCast_ne_top _) using 2
    simp⟩

theorem push_average (g : G) (u : ℕ → ProbabilityMeasure Ω) (n : ℕ) :
    T.push g (average u n) = average (T.push g ∘ u) n := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (T.act g) (((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (n+1), (u i : Measure Ω)) =
    ((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ i ∈ Finset.range (n+1), Measure.map (T.act g) (u i : Measure Ω)
  rw [Measure.map_smul _ (T.shift g).measurable.aemeasurable,
    Measure.map_finset_sum (T.shift g).measurable.aemeasurable]

theorem average_laws {D : Subgroup G} {u : ℕ → ProbabilityMeasure Ω}
    (h : ∀ i, u i ∈ T.laws D) (n : ℕ) : average u n ∈ T.laws D := by
  rw [T.mem_laws]
  intro g hg
  rw [T.push_average, show T.push g ∘ u = u from funext fun i =>
    (T.mem_laws _ _).mp (h i) g hg]

variable [CompactSpace Ω]

theorem integral_average (u : ℕ → ProbabilityMeasure Ω) (n : ℕ) (f : C(Ω,ℝ)) :
    ∫ x, f x ∂(average u n : Measure Ω) =
      (∑ i ∈ Finset.range (n+1), ∫ x, f x ∂(u i : Measure Ω)) / ↑(n+1 : ℕ) := by
  change ∫ x, f x ∂((↑(n+1 : ℕ) : ℝ≥0∞)⁻¹ •
    ∑ i ∈ Finset.range (n+1), (u i : Measure Ω)) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun _ _ =>
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    smul_eq_mul,div_eq_inv_mul]

theorem average_boundary (g : G) (ν : ProbabilityMeasure Ω) (f : C(Ω,ℝ)) :
    let u : ℕ → ProbabilityMeasure Ω := fun n => T.push (g^n) ν
    Tendsto (fun n => (∫ x, f x ∂(T.push g (average u n) : Measure Ω)) -
      ∫ x, f x ∂(average u n : Measure Ω)) atTop (𝓝 0) := by
  intro u
  let a (n : ℕ) := ∫ x, f x ∂(u n : Measure Ω)
  have bound (n : ℕ) : ‖a n‖ ≤ ‖f‖ := by
    simpa [a] using norm_integral_le_of_norm_le_const
      (μ := (u n : Measure Ω)) (ae_of_all _ f.norm_coe_le_norm)
  have step : T.push g ∘ u = fun n => u (n+1) := by
    ext1 n
    change T.push _ (T.push _ _) = T.push _ _
    rw [← T.push_mul,pow_succ]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have major : Tendsto (fun n : ℕ => (‖f‖ + ‖f‖) / ↑(n+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds major
    (fun _ => norm_nonneg _) fun n => ?_
  rw [sub_zero,T.push_average, step,integral_average,integral_average,← sub_div,
    ← Finset.sum_sub_distrib, Finset.sum_range_sub a, norm_div, Real.norm_of_nonneg
      (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right
    ((norm_sub_le _ _).trans (add_le_add (bound _) (bound _))) (Nat.cast_nonneg _)

end Motion

end QINilpotent.PaperI.Hull
