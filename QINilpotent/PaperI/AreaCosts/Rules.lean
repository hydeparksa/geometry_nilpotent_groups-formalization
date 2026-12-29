module

public import QINilpotent.PaperI.AreaCosts.Powers

/-! The bisection and replacement rules also apply directly to bounded pairings. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {A B : ℝ → Hilbert μ} {u v w d : ℝ} {D E : ℝ → ℝ → Hilbert μ}
    {U : Flow μ} {x y z : Hilbert μ}

theorem UnitCost.product (h : UnitCost A) (j : UnitCost B) :
    UnitCost (fun t => product (A t) (B t)) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  exact ⟨_,holder hK hJ,fun t ht => (b _ ht).product (c _ ht)⟩

theorem UnitCost.total [IsProbabilityMeasure μ] (h : UnitCost A) (hc : Continuous A) :
    UnitCost (total A) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,fun t ht => ?_⟩
  exact (Bound.segment ht.1 (hc.intervalIntegrable _ _)
    (fun s hs => b s ⟨hs.1, hs.2.trans ht.2⟩)).mono fun p =>
    mul_le_of_le_one_left (hK.nonneg p) ht.2

theorem Flow.velocity_unit (U : Flow μ) (h : PolyMoments μ x) :
    UnitCost (fun t => U.T t x) :=
  ⟨_, h.allowance, fun t _ => U.bound t (.of_poly h)⟩

theorem Flow.primitive_unit [IsProbabilityMeasure μ] (U : Flow μ) (h : PolyMoments μ x) :
    UnitCost (fun t => U.primitive t x) :=
  (U.velocity_unit h).total (U.continuous x)

namespace SplitCost

theorem join (h : SplitCost d (U.defect A)) (j : UnitCost A) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ (∀ t ∈ Icc (0:ℝ) 1, Bound K (A t)) ∧
      ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 1 ≤ s+t →
        Bound (fun p => K p*(s+t)^d) (U.defect A s t) := by
  obtain ⟨K,hK,b⟩ := h
  obtain ⟨J,hJ,c⟩ := j
  refine ⟨_,hK.add hJ,fun t ht =>
    (c t ht).mono fun p => le_add_of_nonneg_left (hK.nonneg p),fun s t hs ht he => ?_⟩
  exact (b s t hs ht he).mono fun p =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hJ.nonneg p))
      (Real.rpow_nonneg (add_nonneg hs ht) _)

theorem growth (h : SplitCost d (U.defect A)) (j : UnitCost A) (hd : 1 < d) :
    ArmCost d A := by
  obtain ⟨K,hK,b,c⟩ := h.join j
  refine bisection hd hK b (U := U) (fun t ht => ?_)
  have hh := c (t/2) (t/2) (by linarith) (by linarith) (by linarith)
  simpa only [Flow.defect,add_halves] using hh

theorem replacement [IsProbabilityMeasure μ] (h : SplitCost d (U.defect A)) (j : UnitCost A)
    (ha : AEStronglyMeasurable A volume) (hd : 0 < d) (he : d < 1) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ ArmCost d (fun t => A t - U.primitive t H) := by
  obtain ⟨K,hK,b,c⟩ := h.join j
  exact AlmostAdditive.replacement (K := K) ⟨hd,he,hK,ha,b,c⟩

end SplitCost

end QINilpotent.PaperI.Areas
