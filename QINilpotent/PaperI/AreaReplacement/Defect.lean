module

public import QINilpotent.PaperI.AreaBounds.Growth
public import QINilpotent.PaperI.AreaBounds.Geometric

/-! Stationary interval quantities with a sublinear additive defect (Paper I §4). -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

noncomputable def Flow.defect (U : Flow μ) (A : ℝ → Hilbert μ) (s t : ℝ) :=
  A (s+t) - A s - U.T s (A t)

structure AlmostAdditive (U : Flow μ) (A : ℝ → Hilbert μ) (γ : ℝ) (K : ℝ≥0∞ → ℝ) : Prop where
  pos : 0 < γ
  small : γ < 1
  cost : Allowance K
  meas : AEStronglyMeasurable A volume
  unit : ∀ t ∈ Icc (0:ℝ) 1, Bound K (A t)
  split : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → 1 ≤ s+t →
    Bound (fun p => K p*(s+t)^γ) (U.defect A s t)

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

theorem interval {t : ℝ} (ht : 0 ≤ t) : IntervalIntegrable A volume 0 t := by
  refine (bisection (show (1:ℝ) < 2 by norm_num) h.cost h.unit
    (U := U) ?_).integrable h.meas ht
  intro s hs
  have hh := h.split (s/2) (s/2) (by linarith) (by linarith) (by linarith)
  unfold Flow.defect at hh
  rw [add_halves] at hh
  exact hh.mono fun p => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hs (by linarith [h.small])) (h.cost.nonneg p)

theorem translated {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => A (u+t)) volume 0 s := by
  have hi := ((h.interval ht).symm.trans (h.interval (add_nonneg hs ht))).comp_add_right t
  simpa only [sub_self,add_sub_cancel_right] using hi

theorem defect_right {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => U.defect A u t) volume 0 s :=
  ((h.translated hs ht).sub (h.interval hs)).sub
    ((U.continuous (A t)).intervalIntegrable _ _)

theorem defect_left {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => U.defect A s u) volume 0 t := by
  have hi : IntervalIntegrable (fun u => U.T s (A u)) volume 0 t :=
    ⟨(U.T s).integrable_comp (h.interval ht).1, (U.T s).integrable_comp (h.interval ht).2⟩
  simp only [Flow.defect,add_comm s]
  exact ((h.translated ht hs).sub intervalIntegrable_const).sub hi

end AlmostAdditive

end QINilpotent.PaperI.Areas
