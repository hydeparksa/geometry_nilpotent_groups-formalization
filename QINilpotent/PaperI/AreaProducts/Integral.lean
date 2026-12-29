module

public import QINilpotent.PaperI.AreaProducts.Compact

/-! Integrating regular fields, and moving a fixed multiplier through the integral. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable [IsProbabilityMeasure μ] {f : ℝ → Hilbert μ} {K : ℝ≥0∞ → ℝ} {a b : ℝ}

theorem Bound.interval (hi : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ uIcc a b, Bound K (f t)) :
    Bound (fun p => |b-a| * K p) (∫ t in a..b, f t) := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at h
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    exact integral hab hi h
  · rw [uIcc_of_ge hab] at h
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hab),intervalIntegral.integral_symm]
    exact (integral hab hi.symm h).neg

theorem Regular.total (h : Regular f) : Regular (total f) := by
  refine .of_continuous (intervalIntegral.continuous_primitive
    h.continuous.intervalIntegrable 0) fun t => ?_
  let R := |t| + 1
  obtain ⟨K,hK⟩ := h.compact (isCompact_Icc (a := -R) (b := R))
  refine ⟨fun p => R * |K p|,?_⟩
  have ht : |t| < R := by unfold R; linarith
  have hr : 0 ≤ R := (abs_nonneg _).trans ht.le
  filter_upwards [Icc_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2] with s hs
  have hi : uIcc 0 s ⊆ Icc (-R) R :=
    Icc_subset_Icc (le_min (by linarith) hs.1) (max_le hr hs.2)
  refine (Bound.interval (h.continuous.intervalIntegrable 0 s)
    (fun z hz => hK z (hi hz))).mono fun p => ?_
  rw [sub_zero]
  exact (mul_le_mul_of_nonneg_left (le_abs_self (K p)) (abs_nonneg s)).trans
    (mul_le_mul_of_nonneg_right (abs_le.mpr hs) (abs_nonneg _))

theorem Flow.regular (U : Flow μ) {x : Hilbert μ} (h : All x) :
    Regular (fun t => U.primitive t x) :=
  (U.orbit h).total

theorem Regular.product_integral (h : Regular f) (x : Hilbert μ) (a b : ℝ) :
    Areas.product x (∫ t in a..b, f t) = ∫ t in a..b, Areas.product x (f t) := by
  have h4 := h.fourth_cont.intervalIntegrable (μ := volume) a b
  have he := embed.intervalIntegral_comp_comm h4
  simp_rw [fun t => embed_fourth (h.all t)] at he
  rw [he,Areas.product,fourth_embed]
  exact ((times (fourth x)).intervalIntegral_comp_comm h4).symm

end QINilpotent.PaperI.Areas
