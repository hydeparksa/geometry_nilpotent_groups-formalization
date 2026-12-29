module

public import QINilpotent.PaperI.ListSquare.Algebra
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Passage from finite estimates to polynomial moments by almost sure convergence. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

theorem lp_limit_ae [IsFiniteMeasure μ] {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {u : ι → Ω → ℝ} {M : ℝ} (m : ∀ i, MemLp (u i) p μ)
    (b : ∀ i, lpNorm (u i) p μ ≤ M) (hM : 0 ≤ M) (h : AEStronglyMeasurable U μ)
    (e : ∀ᵐ ω ∂μ, Tendsto (fun i => u i ω) l (𝓝 (U ω))) :
    MemLp U p μ ∧ lpNorm U p μ ≤ M := by
  have B : eLpNorm U p μ ≤ ENNReal.ofReal M := by
    refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun i => (m i).aestronglyMeasurable) h e
    exact Eventually.of_forall fun i => (ofReal_lpNorm (m i)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (b i))
  exact ⟨memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (B.trans_lt ENNReal.ofReal_lt_top),
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top B).trans (ENNReal.toReal_ofReal hM).le⟩

variable [IsProbabilityMeasure μ]

theorem lp_exponent {q : ℝ≥0∞} (m : MemLp U q μ) (e : p ≤ q) :
    lpNorm U p μ ≤ lpNorm U q μ :=
  ENNReal.toReal_mono m.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le e)

theorem all_of_large (h : ∀ q : ℝ≥0∞, 2 ≤ q → q ≠ ∞ → MemLp U q μ) :
    HasMoments μ U := by
  intro p hp
  rcases le_total p 2 with e|e
  · exact (h 2 le_rfl (by simp)).mono_exponent e
  · exact h p e hp

omit [IsProbabilityMeasure μ] in
theorem HasMoments.sum {ι : Type*} (s : Finset ι) {x : ι → Ω → ℝ}
    (h : ∀ i ∈ s, HasMoments μ (x i)) :
    HasMoments μ (fun ω => ∑ i ∈ s, x i ω) :=
  fun p hp => memLp_finsetSum s fun i hi => h i hi p hp

/-- Uniform integrals of partial sums suffice for almost sure summability. -/
theorem summable_ae_of_positive {M : ℝ} (m : ∀ n, HasMoments μ (B n))
    (h : ∀ n ω, 0 ≤ B n ω) (b : ∀ s : Finset ℕ,
      lpNorm (fun ω => ∑ n ∈ s, B n ω) 2 μ ≤ M) :
    ∀ᵐ ω ∂μ, Summable (fun n => B n ω) := by
  have S : Summable (fun n => lpNorm (B n) 1 μ) := by
    apply summable_of_sum_le (c := M) (fun _ => lpNorm_nonneg)
    intro s
    have ms := HasMoments.sum s (fun n _ => m n)
    apply le_trans _ ((lp_exponent (ms 2 (by simp)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (b s))
    rw [lpNorm_one_eq_integral_norm ms.meas]
    simp_rw [fun n => lpNorm_one_eq_integral_norm (m n).meas,
      fun n ω => Real.norm_of_nonneg (h n ω),
      fun ω => Real.norm_of_nonneg (Finset.sum_nonneg (fun n (_ : n ∈ s) => h n ω))]
    exact (integral_finsetSum s (fun n _ => (m n 1 (by simp)).integrable le_rfl)).symm.le
  have T : ∑' n, eLpNorm (B n) 1 μ ≠ ∞ := by
    rw [show (fun n => eLpNorm (B n) 1 μ) =
      fun n => ENNReal.ofReal (lpNorm (B n) 1 μ) from
      funext fun n => (ofReal_lpNorm (m n _ (by simp))).symm,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ => lpNorm_nonneg) S]
    exact ENNReal.ofReal_ne_top
  exact (summable_norm_of_tsum_eLpNorm_ne_top le_rfl T).mono fun _ e => e.of_norm

theorem moments_tsum_of_positive {K : ℝ≥0∞ → ℝ} (hk : Allowance K)
    (m : ∀ n, HasMoments μ (B n)) (h : ∀ n ω, 0 ≤ B n ω)
    (b : ∀ s : Finset ℕ, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (fun ω => ∑ n ∈ s, B n ω) p μ ≤ K p) :
    PolyMoments μ (fun ω => ∑' n, B n ω) := by
  have e := summable_ae_of_positive m h (fun s => b s 2 le_rfl (by simp))
  have g (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :=
    lp_limit_ae (l := (atTop : Filter ℕ))
      (fun N => memLp_finsetSum (Finset.range N) fun n _ => m n p ht)
      (fun N => b (Finset.range N) p hp ht) (hk.nonneg p)
      (AEStronglyMeasurable.tsum (fun n => (m n).meas))
      (e.mono fun _ eq => eq.hasSum.tendsto_sum_nat)
  exact ⟨all_of_large (fun _ hp ht => (g _ hp ht).1),hk.cost.mono (fun _ hp ht => (g _ hp ht).2)⟩

end QINilpotent.PaperI.Scaling
