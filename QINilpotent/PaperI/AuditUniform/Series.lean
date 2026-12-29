module

public import QINilpotent.PaperI.AuditUniform.Cost

/-! A geometric series of positive arrays. The one exceptional set for convergence can be chosen independently of the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Uniform
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → ℝ} {D E : ℝ≥0∞ → ℝ} {q : Bool}
variable [IsProbabilityMeasure μ] {U : ℕ → ℕ → Ω → ℝ}

theorem Control.geometric (d : Allowance D)
    (a : ∀ i, Control μ q (fun p => (1/2:ℝ)^i * D p) (U i))
    (pos : ∀ i n o, 0 ≤ U i n o) :
    Control μ q (fun p => 2 * D p) (fun n o => ∑' i, U i n o) ∧
    ∀ᵐ o ∂μ, ∀ n, Summable (fun i => U i n o) := by
  have b (s : Finset ℕ) :
      Control μ q (fun p => 2 * D p) (fun n o => ∑ i ∈ s, U i n o) := by
    refine (Control.sum s a).weaken (fun p => ?_)
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (d.nonneg p)
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1))
    have h' := h.summable.sum_le_tsum s (fun j _ => by positivity)
    rw [h.tsum_eq] at h'
    norm_num at h'
    exact h'
  have ae : ∀ᵐ o ∂μ, ∀ n, Summable (fun i => U i n o) := by
    refine ae_all_iff.mpr (fun n => ?_)
    exact summable_ae_of_positive (fun i => (a i).all n) (fun i => pos i n)
      (fun s => (b s).row n 2 le_rfl (by simp))
  have all (n) : HasMoments μ (fun o => ∑' i, U i n o) :=
    (moments_tsum_of_positive (d.scale zero_le_two) (fun i => (a i).all n)
      (fun i => pos i n) (fun s => (b s).row n)).all
  refine ⟨⟨all,fun s w p hp ht => ?_⟩,ae⟩
  apply (lp_limit_ae (l := (atTop : Filter ℕ))
    (fun N => squareNorm_moments (b (Finset.range N)).all s p ht)
    (fun N => (b (Finset.range N)).bound s w p hp ht)
    (mul_nonneg zero_le_two (d.nonneg p)) (squareNorm_moments all s).meas ?_).2
  filter_upwards [ae] with o r
  exact (tendsto_finsetSum s fun i _ => (r i).hasSum.tendsto_sum_nat.pow 2).sqrt

end QINilpotent.PaperI.Estimates.Uniform
