module

public import QINilpotent.PaperI.AreaWeighted.Multipliers

/-! Integration raises the physical cost by one. Scaling an arm then restores the units of the original list. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {a d u : ℝ} {f : ℝ → Hilbert μ}

theorem ArmCost.total [IsProbabilityMeasure μ] (h : ArmCost u f) (hc : Continuous f) :
    ArmCost (1+u) (Areas.total f) := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨_,hK,fun R hR t ht => ?_⟩
  refine (Bound.segment ht.1 (hc.intervalIntegrable _ _)
    (fun s hs => b R hR s ⟨hs.1,hs.2.trans ht.2⟩)).mono fun p => ?_
  rw [Real.rpow_add (by linarith : 0 < R),Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right ht.2 (mul_nonneg (hK.nonneg p)
    (Real.rpow_nonneg (by linarith : 0 ≤ R) _))).trans_eq (by ring)

theorem ArmCost.half (h : ArmCost u f) (ha : 0 ≤ a) (hd : a*u ≤ d) :
    CostOn (Icc (0:ℝ) 1) d (fun n t => f ((2^n:ℝ)^a*t)) :=
  ((h.scale ha (univ : Set Unit)).raise hd).comp (i := fun _ t => ((),t))
    (fun _ _ ht => ⟨mem_univ _,ht⟩)

end QINilpotent.PaperI.Areas
