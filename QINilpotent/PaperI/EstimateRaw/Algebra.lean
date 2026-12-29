module

public import QINilpotent.PaperI.EstimateRaw.Basic
public import QINilpotent.PaperI.EstimateTests.Square

/-! Algebra of simultaneous estimates on random tempered distributions.
Scale-independent random factors are handled by the square majorant. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {W U : Raw L Ω}

noncomputable def factorRaw (r : Ω → ℝ) (W : Raw L Ω) : Raw L Ω :=
  fun n ω => r ω • W n ω

namespace RawHigh

theorem zero : RawHigh e μ (Square μ) ν (0 : Raw L Ω) := by
  refine ⟨0,fun _ _ => ⟨0,_,Square.zero,Eventually.of_forall fun _ _ _ _ _ _ => ?_⟩⟩
  exact (abs_zero (α := ℝ)).le

theorem add (h : RawHigh e μ (Square μ) ν W) (k : RawHigh e μ (Square μ) ν U) :
    RawHigh e μ (Square μ) ν (W+U) := by
  obtain ⟨m,h⟩ := h
  obtain ⟨l,k⟩ := k
  refine ⟨max m l,fun K hK => ?_⟩
  obtain ⟨b,B,hB,f⟩ := h K hK
  obtain ⟨d,D,hD,g⟩ := k K hK
  refine ⟨max b d,_,hB.add hD,?_⟩
  filter_upwards [f,g] with ω a c
  intro n φ hs hc ht
  have t := a n φ hs (hc.mono (le_max_left _ _)) (ht.mono (le_max_left _ _) le_rfl)
  have s := c n φ hs (hc.mono (le_max_right _ _)) (ht.mono (le_max_right _ _) le_rfl)
  exact (abs_add_le _ _).trans (add_le_add t s)

theorem sum {ι : Type*} (s : Finset ι) {x : ι → Raw L Ω}
    (h : ∀ i ∈ s, RawHigh e μ (Square μ) ν (x i)) :
    RawHigh e μ (Square μ) ν (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))

theorem factor (h : RawHigh e μ (Square μ) ν W) {r : Ω → ℝ} (hr : PolyMoments μ r) :
    RawHigh e μ (Square μ) ν (factorRaw r W) := by
  obtain ⟨m,h⟩ := h
  refine ⟨m,fun K hK => ?_⟩
  obtain ⟨b,B,hB,f⟩ := h K hK
  refine ⟨b,_,hB.mul hr.abs,?_⟩
  filter_upwards [f] with ω a
  intro n φ hs hc ht
  change |r ω * W n ω (asSchwartz φ)| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (a n φ hs hc ht) (abs_nonneg _)

theorem scale [IsProbabilityMeasure μ] (h : RawHigh e μ (Square μ) ν W) (c : ℝ) :
    RawHigh e μ (Square μ) ν (c • W) :=
  h.factor (PolyMoments.const c)

end RawHigh

end QINilpotent.PaperI.Estimates
