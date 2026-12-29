module

public import QINilpotent.PaperI.ReturnCost.Prefix

/-! A negative-height difference has a limit. Geometric convolution controls the tail in the same mixed norm. -/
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
    {B C : ℕ → Ω → ℝ} {K : ℝ≥0∞ → ℝ} {x y : Hilbert μ}
    {u v : ℕ → Hilbert μ} {s a b q : ℝ} {d : Mode}

theorem Paid.converges (hs : s < 0) (h : Paid d s (fun n => u (n+1) - u n)) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  obtain ⟨K,_,b⟩ := h.bounds
  have t := summable_geometric_of_lt_one (show 0 ≤ (2 : ℝ)^s by positivity) (contraction hs)
  have sw : Summable (fun n => u (n+1) - u n) :=
    .of_norm_bounded (t.mul_left (K 2)) fun n => by
      simpa only [length_pow] using (b n).norm
  refine ⟨(∑' n, (u (n+1)-u n)) + u 0,?_⟩
  simpa only [Finset.sum_range_sub,sub_add_cancel] using
    sw.hasSum.tendsto_sum_nat.add_const (u 0)

theorem tail_ae {w : ℕ → Hilbert μ} (hq : 0 ≤ q)
    (hu : Tendsto (fun m => ∑ k ∈ Finset.range m, -(q^k) • w k) atTop (𝓝 x))
    (hs : ∀ᵐ ω ∂μ, Summable (fun k : ℕ => q^k * |w k ω|)) :
    ∀ᵐ ω ∂μ, |x ω| ≤ |(∑' k : ℕ, q^k * |w k ω|)| := by
  obtain ⟨i,_,hi⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let z (k : ℕ) := -(q^k) • w k
  filter_upwards [hi,hs,ae_all_iff.mpr (fun k => Lp.coeFn_smul (-(q^k)) (w k)),
    ae_all_iff.mpr (fun m => Lp.coeFn_fun_finsetSum (Finset.range m) z)] with ω h b a c
  apply le_of_tendsto' h.abs
  intro j
  change |(∑ k ∈ Finset.range (i j), z k) ω| ≤ _
  rw [c]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans (Finset.sum_le_sum (g := fun k => q^k * |w k ω|) fun k _ => ?_)
    ((b.sum_le_tsum _ (fun k _ => mul_nonneg (pow_nonneg hq _) (abs_nonneg _))).trans
      (le_abs_self _))
  simp only [z,a k,Pi.smul_apply,smul_eq_mul,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hq k)]
  exact le_rfl

theorem lower_telescope (s : ℝ) (u : ℕ → Hilbert μ) (n m : ℕ) :
    (∑ k ∈ Finset.range m, -(((2 : ℝ)^s)^k) •
      lower s (fun j => u (j+1) - u j) (n+k)) =
        ((2^n : ℝ)^s)⁻¹ • (u n - u (n+m)) := by
  have e := Finset.sum_range_sub' (fun k => u (n+k)) m
  rw [Nat.add_zero] at e
  rw [← e,Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ((2 : ℝ)^s)^k ≠ 0 := by positivity
  rw [lower,length_pow (n+k),length_pow n,neg_smul,smul_smul,pow_add,mul_inv]
  rw [mul_left_comm,mul_inv_cancel₀ h,mul_one,← smul_neg,neg_sub,Nat.add_assoc]

theorem Paid.tail [IsProbabilityMeasure μ] (hs : s < 0)
    (h : Paid d s (fun n => u (n+1) - u n)) (hx : Tendsto u atTop (𝓝 x)) :
    Paid d s (fun n => u n - x) := by
  have hq : 0 ≤ (2 : ℝ)^s := by positivity
  refine Mode.dominated (Mode.geometric h hq (contraction hs))
    (fun _ => (Lp.memLp _).aestronglyMeasurable) fun n => ?_
  refine tail_ae (w := fun k => lower s (fun j => u (j+1) - u j) (n+k)) hq ?_
    ((Mode.bounded h).summable hq (contraction hs) n)
  simp_rw [lower_telescope]
  have z : Tendsto (fun m => u (n+m)) atTop (𝓝 x) := by
    simpa only [add_comm n] using (tendsto_add_atTop_iff_nat n).mpr hx
  exact tendsto_const_nhds.smul (tendsto_const_nhds.sub z)

end QINilpotent.PaperI.Returns
