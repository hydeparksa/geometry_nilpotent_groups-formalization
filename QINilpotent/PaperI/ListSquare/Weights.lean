module

public import QINilpotent.PaperI.ListSquare.Series

/-! Summable scalar weights preserve the polynomial dependence on p. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

variable [IsProbabilityMeasure μ] {w : ℕ → ℝ} {K : ℝ≥0∞ → ℝ}

theorem weighted_series (hw : Summable w) (pos : ∀ n, 0 ≤ w n) (hK : Allowance K)
    (m : ∀ n, HasMoments μ (B n)) (b : ∀ n, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (B n) p μ ≤ K p) :
    (∀ᵐ ω ∂μ, Summable (fun n => w n * |B n ω|)) ∧
    HasMoments μ (fun ω => ∑' n, w n * |B n ω|) ∧
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      lpNorm (fun ω => ∑' n, w n * |B n ω|) p μ ≤ (∑' n, w n) * K p := by
  let f (n : ℕ) (ω : Ω) := w n * |B n ω|
  have mf (n : ℕ) : HasMoments μ (f n) := fun p ht => (m n p ht).norm.const_smul (w n)
  have bound (s : Finset ℕ) (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :
      lpNorm (fun ω => ∑ n ∈ s, f n ω) p μ ≤ (∑' n, w n) * K p := by
    have H := lpNorm_sum_le (s := s) (f := f) (fun n _ => mf n p ht) (le_trans (by norm_num) hp)
    rw [show (∑ n ∈ s, f n) = fun ω => ∑ n ∈ s, f n ω from funext fun ω =>
      Finset.sum_apply ω s f] at H
    apply H.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (hw.sum_le_tsum s (fun n _ => pos n)) (hK.nonneg p))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    have e := lp_scalar (μ := μ) p (w n) (fun ω => ‖B n ω‖)
    rw [abs_of_nonneg (pos n),lpNorm_norm (m n).meas] at e
    exact e.le.trans (mul_le_mul_of_nonneg_left (b n p hp ht) (pos n))
  have pos' (n : ℕ) (ω : Ω) : 0 ≤ f n ω := mul_nonneg (pos _) (abs_nonneg _)
  have S := summable_ae_of_positive mf pos' (fun s => bound s 2 le_rfl (by simp))
  have e (p : ℝ≥0∞) (hp : 2 ≤ p) (ht : p ≠ ∞) :=
    lp_limit_ae (l := (atTop : Filter ℕ))
      (fun N => memLp_finsetSum (Finset.range N) fun n _ => mf n p ht)
      (fun N => bound (Finset.range N) p hp ht) (mul_nonneg (tsum_nonneg pos) (hK.nonneg p))
      (AEStronglyMeasurable.tsum (fun n => (mf n).meas))
      (S.mono fun _ eq => eq.hasSum.tendsto_sum_nat)
  exact ⟨S,all_of_large (fun _ hp ht => (e _ hp ht).1),fun _ hp ht => (e _ hp ht).2⟩

theorem Square.of_decay (hw : Summable w) (pos : ∀ n, 0 ≤ w n)
    (h : BoundedSeq μ B) : Square μ (fun n ω => w n * B n ω) := by
  obtain ⟨K,hK,b⟩ := h.bound
  obtain ⟨S,m,c⟩ := weighted_series hw pos hK h.all b
  have P : PolyMoments μ (fun ω => ∑' n, w n * |B n ω|) :=
    ⟨m,(hK.cost.scale (tsum_nonneg pos)).mono c⟩
  refine ⟨fun n _ ht => (h.all n _ ht).const_smul (w n),_,P,fun s => ?_⟩
  filter_upwards [S] with ω hs
  have pos' (n : ℕ) : 0 ≤ w n * |B n ω| := mul_nonneg (pos _) (abs_nonneg _)
  apply le_trans _ (pow_le_pow_left₀ (Finset.sum_nonneg fun n (_ : n ∈ s) => pos' n)
    (hs.sum_le_tsum s (fun n _ => pos' n)) 2)
  rw [pow_two,Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [mul_pow,← sq_abs (B n ω),← mul_pow,pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => pos' j) hn) (pos' n)

end QINilpotent.PaperI.Scaling
