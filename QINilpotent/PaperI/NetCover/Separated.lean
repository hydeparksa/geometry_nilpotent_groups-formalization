module

public import QINilpotent.PaperI.NetTail.Theorem

/-! The elementary volume bound for separated parameters in an arbitrary finite-dimensional norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set I} {f : I → E} {δ R : ℝ}

theorem separated_card {J : Finset I} (hδ : 0 < δ) (hR : 0 < R)
    (bound : ∀ i ∈ J, ‖f i‖ ≤ R)
    (sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ + δ ≤ dist (f i) (f j)) :
    (J.card : ℝ) ≤ ((δ+R)/δ) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hp : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have volume (x : E) (r : ℝ) (hr : 0 < r) :
      μ.real (ball x r) = r ^ finrank ℝ E * μ.real (ball 0 1) := by
    rw [Measure.real,μ.addHaar_ball_of_pos _ hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (by positivity)]
    rfl
  have sub : (⋃ i ∈ J, ball (f i) δ) ⊆ ball 0 (δ+R) :=
    iUnion₂_subset fun i hi => ball_subset_ball' (by rw [dist_zero_right]; gcongr; exact bound i hi)
  have dis : (J : Set I).PairwiseDisjoint (fun i => ball (f i) δ) :=
    fun i hi j hj hij => ball_disjoint_ball (sep i hi j hj hij)
  have m := measureReal_mono (μ := μ) sub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),volume _ _ (by positivity)] at m
  simp only [volume _ δ hδ,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at m
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right m hp

end QINilpotent.PaperI.Geometry
