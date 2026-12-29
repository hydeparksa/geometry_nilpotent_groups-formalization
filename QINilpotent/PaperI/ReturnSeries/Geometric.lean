module

public import QINilpotent.PaperI.ReturnSeries.Uniform

/-! A geometric sum of uniformly summable families is uniformly summable, including all finite truncations. -/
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

theorem geometric_prefix (hq : 0 ≤ q) (hl : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, q^j ≤ (1-q)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hq hl]
  exact (summable_geometric_of_lt_one hq hl).sum_le_tsum _ (fun j _ => pow_nonneg hq j)

theorem weighted_prefix (hq : 0 ≤ q) (hl : q < 1) {C : ℝ} (hc : 0 ≤ C)
    (m : ℕ) {a : ℕ → ℝ} (b : ∀ j ∈ Finset.range m, a j ≤ q^j * C) :
    ∑ j ∈ Finset.range m, a j ≤ (1-q)⁻¹ * C := by
  refine (Finset.sum_le_sum b).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric_prefix hq hl _) hc

theorem UniformSeries.geometric (h : UniformSeries u) (hq : 0 ≤ q) (hl : q < 1) :
    UniformSeries (fun m n => ∑ j ∈ Finset.range m, q^j • u j n) := by
  have eq (m : ℕ) (s : Finset ℕ) : ∑ n ∈ s, ∑ j ∈ Finset.range m, q^j • u j n =
      ∑ j ∈ Finset.range m, q^j • ∑ n ∈ s, u j n := by
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
  have z : 0 < 1-q := sub_pos.mpr hl
  obtain ⟨K,hK,b⟩ := h.bounds
  have C (s : Finset ℕ) (j : ℕ) := (b j s).scale (pow_nonneg hq j)
  refine ⟨⟨_,hK.scale (show 0 ≤ (1-q)⁻¹ by positivity),fun m s => ?_⟩,fun ε he => ?_⟩
  · rw [eq]
    refine ⟨All.sum (fun j _ => (C s j).all),fun p hp ht => ?_⟩
    exact (size_sum (le_trans (by norm_num) hp) ht (fun j _ => (C s j).all)).trans
      (weighted_prefix hq hl (hK.nonneg p) _ (fun j _ => (C s j).le _ hp ht))
  · obtain ⟨s,a⟩ := h.tails _ (mul_pos z he)
    refine ⟨s,fun m t ht => ?_⟩
    rw [eq]
    refine (norm_sum_le _ _).trans ((weighted_prefix hq hl (mul_pos z he).le _ ?_).trans_eq
      (inv_mul_cancel_left₀ z.ne' _))
    intro j _
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hq j)]
    exact mul_le_mul_of_nonneg_left (a j t ht) (pow_nonneg hq j)

end QINilpotent.PaperI.Returns
