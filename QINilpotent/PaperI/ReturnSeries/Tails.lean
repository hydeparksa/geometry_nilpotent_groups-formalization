module

public import QINilpotent.PaperI.ReturnSeries.Geometric

/-! Fubini at exponent two gives a scalar square series, hence a single truncation controlling all the Hilbert tails. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : ℕ → ℕ → Hilbert μ} {w : ℕ → Hilbert μ} {q : ℝ}

variable [IsProbabilityMeasure μ]

theorem square_sum (h : Areas.Squares w) (s : Finset ℕ) :
    lpNorm (squareNorm s (fun n => (w n : Ω → ℝ))) 2 μ ^ 2 =
      ∑ n ∈ s, ‖w n‖ ^ 2 := by
  rw [lp_to_square (squareNorm_moments h.raw.all s)]
  simp only [squareNorm,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [integral_finsetSum s (fun n _ => (h.raw.all n).sq.integrable)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← lp_to_square (h.raw.all n),← size_two]
  rfl

theorem square_summable (h : Areas.Squares w) :
    Summable (fun n => ‖w n‖ ^ 2) := by
  obtain ⟨U,hU,b⟩ := h.raw.majorant
  apply summable_of_sum_le (fun n => sq_nonneg _) (c := lpNorm U 2 μ ^ 2)
  intro s
  rw [← square_sum h s]
  exact pow_le_pow_left₀ lpNorm_nonneg
    (squareNorm_bound h.raw.all hU (b s) (by simp)) _

theorem square_tails (h : Areas.Squares w) (ε : ℝ) (he : 0 < ε) :
    ∃ s : Finset ℕ, ∀ t : Finset ℕ, Disjoint t s →
      lpNorm (squareNorm t (fun n => (w n : Ω → ℝ))) 2 μ ≤ ε := by
  obtain ⟨s,b⟩ := summable_iff_vanishing_norm.mp (square_summable h) _
    (show 0 < ε^2 by positivity)
  refine ⟨s,fun t ht => ?_⟩
  apply (sq_le_sq₀ lpNorm_nonneg he.le).mp
  rw [square_sum h t]
  exact (le_abs_self _).trans (b t ht).le

end QINilpotent.PaperI.Returns
