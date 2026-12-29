module

public import QINilpotent.PaperI.AreaBounds.Moment

/-! Geometric differences give a Hilbert limit with a quantitative tail in every moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Bound
variable {K : ℝ≥0∞ → ℝ} {u : ℕ → Hilbert μ} {q : ℝ}

theorem diff (hq' : q < 1)
    (h : ∀ n : ℕ, Bound (fun p => K p*q^n) (u (n+1)-u n)) {m n : ℕ} (hmn : m ≤ n) :
    Bound (fun p => K p*(q^m-q^n)/(1-q)) (u n-u m) := by
  induction n,hmn using Nat.le_induction with
  | base =>
    simpa using zero (μ := μ)
  | succ n _ ih =>
    have j := (h n).add ih
    rw [sub_add_sub_cancel] at j
    refine j.mono fun p => le_of_eq ?_
    have hh := (sub_pos.mpr hq').ne'
    rw [pow_succ]
    field_simp
    ring

theorem geometric [IsFiniteMeasure μ] (hK : Allowance K) (hq : 0 ≤ q) (hq' : q < 1)
    (base : Bound K (u 0))
    (h : ∀ n : ℕ, Bound (fun p => K p*q^n) (u (n+1)-u n)) :
    ∃ H : Hilbert μ, PolyMoments μ H ∧
      ∀ n : ℕ, Bound (fun p => K p*q^n/(1-q)) (H-u n) := by
  have hh : CauchySeq u := cauchySeq_of_le_geometric q (K 2) hq' fun n => by
    rw [dist_comm,dist_eq_norm]
    exact (h n).norm
  obtain ⟨H,hH⟩ := cauchySeq_tendsto_of_complete hh
  have tail (m : ℕ) : Bound (fun p => K p*q^m/(1-q)) (H-u m) := by
    refine limit (hH.sub_const (u m)) ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (diff hq' h hn).mono fun p =>
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (pow_nonneg hq n)) (hK.nonneg p)) (sub_nonneg.mpr hq'.le)
  refine ⟨H,?_,tail⟩
  have ht := (tail 0).add base
  rw [sub_add_cancel] at ht
  exact (ht.mono fun p => le_of_eq (by simp [div_eq_inv_mul])).poly
    ((hK.scale (inv_nonneg.mpr (sub_nonneg.mpr hq'.le))).add hK)

end Bound

end QINilpotent.PaperI.Areas
