module

public import QINilpotent.PaperI.ListSquare.Limits

/-! Uniform finite square estimates imply the estimate on the whole sequence. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

theorem HasMoments.sq (h : HasMoments μ U) : HasMoments μ (fun ω => U ω ^ 2) := by
  simpa only [smul_eq_mul,pow_two] using h.smul h

theorem PolyMoments.sq (h : PolyMoments μ U) : PolyMoments μ (fun ω => U ω ^ 2) := by
  simpa only [smul_eq_mul,pow_two] using h.smul h

namespace Square

theorem ae_sum (h : Square μ B) : ∀ᵐ ω ∂μ, Summable (fun n => B n ω ^ 2) := by
  obtain ⟨U,_,b⟩ := h.majorant
  filter_upwards [ae_all_iff.mpr b] with ω hb
  exact summable_of_sum_le (fun _ => sq_nonneg _) hb

theorem tsum (h : Square μ B) : PolyMoments μ (fun ω => ∑' n, B n ω ^ 2) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine hU.sq.of_le (AEStronglyMeasurable.tsum (fun n => (h.all n).sq.meas)) ?_
  filter_upwards [ae_all_iff.mpr b,h.ae_sum] with ω hb he
  rw [abs_of_nonneg (tsum_nonneg fun _ => sq_nonneg _),abs_of_nonneg (sq_nonneg _)]
  exact le_of_tendsto he.hasSum (Eventually.of_forall hb)

variable [IsProbabilityMeasure μ]

theorem of_partial {K : ℝ≥0∞ → ℝ} (hk : Allowance K)
    (m : ∀ n, HasMoments μ (B n)) (b : ∀ s : Finset ℕ,
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → lpNorm (fun ω => ∑ n ∈ s, B n ω ^ 2) p μ ≤ K p) :
    Square μ B := by
  have pos (n : ℕ) (ω : Ω) : 0 ≤ B n ω ^ 2 := sq_nonneg _
  have P := moments_tsum_of_positive hk (fun n => (m n).sq) pos b
  refine ⟨m,_,(PolyMoments.const (μ := μ) (1 : ℝ)).add P,fun s => ?_⟩
  filter_upwards [summable_ae_of_positive (fun n => (m n).sq) pos
    (fun s => b s 2 le_rfl (by simp))] with ω hs
  apply (hs.sum_le_tsum s (fun n _ => sq_nonneg _)).trans
  nlinarith [sq_nonneg ((∑' n, B n ω ^ 2) + (1/2 : ℝ))]

end Square

end QINilpotent.PaperI.Scaling
