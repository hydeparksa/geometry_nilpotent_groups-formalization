module

public import QINilpotent.PaperI.EstimateEnergy.LocalCutoff

/-!
# A common cut-off for spatial and auxiliary letters

Treat an auxiliary square as a heat row with one spatial letter and
zero time derivative. This estimates every first derivative required
for the averaging argument except the time derivative.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak
open scoped ContDiff

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ}
    (Y : L) (I : Finset ι) (X : ι → L) {K U : Set G}
    [IsTopologicalGroup G] {χ : G → ℝ}
    [FiniteDimensional ℝ L] (H : Stratified e δ i d)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [Fintype ι]

include H in
theorem cutoff_rows (hχ : smooth e χ) (hU : IsCompact U) (hK : IsCompact K)
    (hu : U ⊆ interior K) (h : tsupport χ ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : G → ℝ} {M : ℝ}, smooth e f → 0 ≤ M →
      (∫ z in K, f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in K, heatRow e Y I X f z ^ 2 ∂μ) ≤ M^2 →
      (∀ j ∉ I, X j ≠ Y → (∫ z in K, field e (X j) (field e (X j) f) z ^ 2 ∂μ) ≤ M^2) →
      let g := fun z => χ z * f z
      realL2 μ g ≤ B*M ∧
      realL2 μ (heatRow e Y I X g) + ∑ j ∈ I, realL2 μ (field e (X j) g) ≤ B*M ∧
      ∀ j, X j ≠ Y → realL2 μ (field e (X j) g) ≤ B*M := by
  obtain ⟨C,hC,est⟩ := cutoff_row Y I X H μ hχ hU hK hu h
  choose D hD aux using fun j => cutoff_row 0 ({j} : Finset ι) X H μ hχ hU hK hu h
  let B := C + I.card * C + ∑ j, D j
  have Bsum : C + I.card * C ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hD j)
  have BC : C ≤ B := (le_add_of_nonneg_right (by positivity)).trans Bsum
  refine ⟨B,hC.trans BC,?_⟩
  intro f M hf hm hf' hh hx g
  obtain ⟨a,b,t⟩ := est hf hm hf' hh
  have le := mul_le_mul_of_nonneg_right BC hm
  refine ⟨a.trans le,?_,?_⟩
  · have s : (∑ j ∈ I, realL2 μ (field e (X j) g)) ≤ ∑ _j ∈ I, C*M := Finset.sum_le_sum t
    rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at s
    exact (add_le_add b s).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right Bsum hm)
  · intro j hj
    by_cases hj' : j ∈ I
    · exact (t j hj').trans le
    have d : D j ≤ B := (Finset.single_le_sum (f := D) (fun k _ => hD k)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left (by positivity))
    have second : (∫ z in K, heatRow e 0 {j} X f z ^ 2 ∂μ) ≤ M^2 := by
      simpa only [heatRow,Finset.sum_singleton,field,map_zero,zero_add] using hx j hj' hj
    exact ((aux j hf hm hf' second).2.2 j (Finset.mem_singleton_self j)).trans
      (mul_le_mul_of_nonneg_right d hm)

end QINilpotent.PaperI.Estimates.Heat.Energy
