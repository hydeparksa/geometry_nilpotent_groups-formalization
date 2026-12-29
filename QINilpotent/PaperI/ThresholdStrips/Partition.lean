module

public import QINilpotent.PaperI.ThresholdStrips.Circle

/-! Realise any summable law on the natural numbers by a measurable partition of the base circle. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

theorem partition {f : ℕ → ℝ} (pos : ∀ i, 0 < f i) (tot : HasSum f 1) :
    ∃ k : Base → ℕ, Measurable k ∧ ∀ i, circle {u | k u = i} = ENNReal.ofReal (f i) := by
  classical
  let a := fun n : ℕ => ∑ i ∈ Finset.range n, f i
  have step (n) : a (n+1) = a n + f n := Finset.sum_range_succ _ _
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact lt_add_of_pos_right _ (pos _)
  have he (u : Base) : ∃ n : ℕ, 1 - Circle.value u < a (n+1) := by
    have hc : Tendsto a atTop (𝓝 1) := tot.tendsto_sum_nat
    exact ((hc.comp (tendsto_add_atTop_nat 1)).eventually
      (lt_mem_nhds (sub_lt_self _ (Circle.mem u).1))).exists
  let k := fun u : Base => Nat.find (he u)
  have low (u : Base) : a (k u) ≤ 1 - Circle.value u := by
    cases hk : k u with
    | zero => simpa [a] using sub_nonneg.mpr (Circle.mem u).2
    | succ i =>
      apply le_of_not_gt
      intro h
      have hh : k u ≤ i := Nat.find_min' (he u) (m := i) h
      omega
  have high (u : Base) : 1 - Circle.value u < a (k u+1) := Nat.find_spec (he u)
  have eq (i : ℕ) :
      {u | k u = i} = Circle.value ⁻¹' Ioc (1 - a (i+1)) (1 - a i) := by
    ext u
    change k u = i ↔ 1 - a (i+1) < Circle.value u ∧ Circle.value u ≤ 1 - a i
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [← h]
      constructor <;> linarith [low u,high u]
    exact le_antisymm (by
      by_contra! hlt
      linarith [inc.monotone (show i+1 ≤ k u from hlt),low u])
      (by
        by_contra! hlt
        linarith [inc.monotone (show k u+1 ≤ i from hlt),high u])
  refine ⟨k,measurable_to_countable' fun i => ?_,fun i => ?_⟩
  · change MeasurableSet {u | k u = i}
    rw [eq]
    exact Circle.measurable measurableSet_Ioc
  have hs : Ioc (1 - a (i+1)) (1 - a i) ⊆ Ioc (0 : ℝ) 1 := by
    have hh : a (i+1) ≤ 1 := by
      exact le_of_tendsto_of_tendsto tendsto_const_nhds tot.tendsto_sum_nat
        ((eventually_ge_atTop (i+1)).mono fun n hn => inc.monotone hn)
    exact Ioc_subset_Ioc (sub_nonneg.mpr hh)
      (sub_le_self _ (Finset.sum_nonneg fun j _ => (pos j).le))
  rw [eq,Circle.law.measure_preimage measurableSet_Ioc.nullMeasurableSet,
    Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hs,Real.volume_Ioc,
    step,show 1 - a i - (1 - (a i + f i)) = f i by ring]

end Threshold.Strips

end QINilpotent.PaperI
