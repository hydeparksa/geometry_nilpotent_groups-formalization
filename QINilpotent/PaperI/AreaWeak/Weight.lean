module

public import QINilpotent.PaperI.AreaWeak.Order

/-! One-dimensional integration by parts with a common majorant for the whole test ball. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {A : ℝ → Hilbert μ} {C : ℝ} {K : ℝ≥0∞ → ℝ} {w h : ℝ → ℝ}

noncomputable def major (C : ℝ) (A : ℝ → Hilbert μ) :=
  |total A 1| + C • ∫ t in (0:ℝ)..1, |total A t|

theorem total_cont (ha : Continuous A) : Continuous (total A) :=
  intervalIntegral.continuous_primitive ha.intervalIntegrable 0

theorem total_deriv (ha : Continuous A) (t : ℝ) : HasDerivAt (total A) (A t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

theorem weighted (ha : Continuous A) (hd : ∀ t, HasDerivAt w (h t) t) (hc : Continuous h) :
    (∫ t in (0:ℝ)..1, w t • A t) =
      w 1 • total A 1 - ∫ t in (0:ℝ)..1, h t • total A t := by
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul (fun t _ => hd t)
    (fun t _ => total_deriv ha t) (hc.intervalIntegrable _ _) (ha.intervalIntegrable _ _),
    show total A 0 = 0 by simp [total],smul_zero,sub_zero]

theorem weighted_le (ha : Continuous A) (hd : ∀ t, HasDerivAt w (h t) t)
    (hc : Continuous h) (hw : |w 1| ≤ 1) (hh : ∀ t, |h t| ≤ C) :
    |∫ t in (0:ℝ)..1, w t • A t| ≤ major C A := by
  have ht := total_cont ha
  rw [major, weighted ha hd hc, sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_smul_eq]
    exact (smul_le_smul_of_nonneg_right hw (abs_nonneg _)).trans_eq (one_smul _ _)
  · rw [abs_neg,← intervalIntegral.integral_smul,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    have h2 : Continuous (fun t => C • |total A t|) := (abs_cont ht).const_smul C
    refine abs_integral ((hc.smul ht).intervalIntegrable _ _).1
      (h2.intervalIntegrable _ _).1 fun t => ?_
    rw [abs_smul_eq]
    exact smul_le_smul_of_nonneg_right (hh t) (abs_nonneg _)

theorem major_bound [IsProbabilityMeasure μ] (ha : Continuous A) (hc : 0 ≤ C)
    (h : ∀ t ∈ Icc (0:ℝ) 1, Bound K (total A t)) :
    Bound (fun p => (1+C)*K p) (major C A) := by
  have hi := Bound.segment zero_le_one ((abs_cont (total_cont ha)).intervalIntegrable _ _)
    (fun t ht => (h _ ht).abs)
  exact ((h 1 ⟨zero_le_one,le_rfl⟩).abs.add (hi.scale hc)).mono fun _ => le_of_eq (by ring)

end QINilpotent.PaperI.Areas
