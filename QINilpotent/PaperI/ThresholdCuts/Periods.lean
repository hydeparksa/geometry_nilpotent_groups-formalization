module

public import QINilpotent.PaperI.ThresholdCuts.Pair
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! The nonconstant periodic vectors of distinct strip widths are orthogonal. Their periods generate a dense subgroup of the line. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

noncomputable def period (R : ℕ → ℝ) (i : ℕ) := 2 * Real.pi * R i

theorem period_pos (ge : ∀ i, 1 ≤ R i) (i : ℕ) : 0 < period R i :=
  mul_pos (by positivity) (zero_lt_one.trans_le (ge i))

noncomputable def modes (i : ℕ) : Space L.S where
  W := (L.flag.M 1).W ⊓ LinearMap.ker
    ((L.S.T (e.exp (period R i • X))).toLinearMap - LinearMap.id)
  closed := (L.flag.M 1).closed.inter ((L.S.T (e.exp (period R i • X)) - 1).isClosed_ker)
  stable g x hx := by
    refine ⟨(L.flag.M 1).stable g x hx.1,?_⟩
    change L.S.T (e.exp (period R i • X)) (L.S.T g x) - L.S.T g x = 0
    rw [L.swap,sub_eq_zero.mp
      (show L.S.T (e.exp (period R i • X)) x - x = 0 from hx.2),sub_self]

theorem modes_mem (i : ℕ) (u : Hilbert L.μ) :
    u ∈ (L.modes i).W ↔ u ∈ (L.flag.M 1).W ∧ L.S.T (e.exp (period R i • X)) u = u :=
  and_congr_right fun _ => sub_eq_zero

theorem modes_le (i : ℕ) : (L.modes i).W ≤ (L.flag.M 1).W := inf_le_left

noncomputable def periods (u : Hilbert L.μ) : AddSubgroup ℝ where
  carrier := {t | L.S.T (e.exp (t • X)) u = u}
  zero_mem' := by simp only [mem_ofPred_eq,zero_smul,e.zero,L.S.one]
  add_mem' := by
    intro a b ha hb
    change L.S.T (e.exp ((a+b) • X)) u = u
    rw [e.line,L.S.mul,show L.S.T (e.exp (b • X)) u = u from hb]
    exact ha
  neg_mem' := by
    intro a ha
    change L.S.T (e.exp ((-a) • X)) u = u
    have h := L.S.inv_apply (e.exp (a • X)) u
    rw [show L.S.T (e.exp (a • X)) u = u from ha] at h
    rwa [neg_smul,e.neg]

variable (ge : ∀ i, 1 ≤ R i) (irr : ∀ i j, i ≠ j → Irrational (R i / R j))
include ge irr

theorem distinct (i j : ℕ) (ne : i ≠ j) (u : Hilbert L.μ)
    (hi : L.S.T (e.exp (period R i • X)) u = u)
    (hj : L.S.T (e.exp (period R j • X)) u = u) : Step.Fixed e L.S X u := by
  have hh : Irrational (period R i / period R j) := by
    have eq : period R i / period R j = R i/R j := by
      have hp := period_pos ge j
      have h := zero_lt_one.trans_le (ge j)
      apply (div_eq_div_iff hp.ne' h.ne').mpr
      unfold period
      ring
    exact eq.symm ▸ irr i j ne
  have hd := dense_addSubgroupClosure_pair_iff.mpr hh
  have hsub : AddSubgroup.closure {period R i,period R j} ≤ L.periods u :=
    by rw [AddSubgroup.closure_le]; exact pair_subset_iff.mpr ⟨hi,hj⟩
  have hc : IsClosed (L.periods u : Set ℝ) :=
    isClosed_eq (line_cont L.strong e X u) continuous_const
  exact fun t => closure_minimal hsub hc (hd t)

theorem orth (i j : ℕ) (ne : i ≠ j) : (L.modes i).W ≤ (L.modes j).Wᗮ := by
  intro u hu
  let v := (L.modes j).P u
  obtain ⟨hv,ev⟩ := (L.modes_mem j v).mp ((L.modes j).mem u)
  have hi : L.S.T (e.exp (period R i • X)) v = v := by
    unfold v
    rw [← Space.comm,((L.modes_mem i u).mp hu).2]
  have hf := L.distinct ge irr i j ne v hi ev
  exact (L.modes j).W.starProjection_apply_eq_zero_iff.mp
    (inner_self_eq_zero.mp (((L.one_mem v).mp hv) v hf))

end Threshold.Strips.Law

end QINilpotent.PaperI
