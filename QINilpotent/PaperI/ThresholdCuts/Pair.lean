module

public import QINilpotent.PaperI.ThresholdCuts.Standard

/-! Derivatives along X have no invariant component, and the skew symmetry of the generator kills the diagonal term along Y. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

variable {u v w : Hilbert L.μ}

theorem derivative_mem (d : L.S.HasD e X v w) : w ∈ (L.flag.M 1).W := by
  apply (L.one_mem w).mpr
  intro y hy
  have hd : L.S.HasD e X y 0 := by
    unfold Action.HasD
    unfold Step.Fixed at hy
    simp_rw [hy]
    exact hasDerivAt_const _ _
  have hh := hd.skew d
  rwa [inner_zero_left,eq_comm,neg_eq_zero] at hh

theorem pair (M : Space L.S) (u : Hilbert L.μ) (d : L.S.HasD e X v w) :
    ⟪M.P u,w⟫ = ⟪M.P ((L.flag.M 1).P u),w⟫ := by
  rw [M.symm,M.symm,(L.flag.M 1).symm,(L.flag.M 1).eq (L.derivative_mem (d.proj M))]

theorem pair_eq (j : ℕ) (u : Hilbert L.μ) (d : L.S.HasD e X v w) :
    ⟪(L.standard j).P u,w⟫ = ⟪(L.standard j).P ((L.flag.M 1).P u),w⟫ :=
  L.pair _ u d

theorem diag_zero (j : ℕ) (d : L.S.HasD e Y u w) :
    ⟪(L.standard j).P ((L.flag.M 1).P u),w⟫ = 0 := by
  let M := (L.flag.band L.strong j 1).piece
  rw [standard,L.flag.single L.strong j 1 ((L.flag.M 1).mem u),
    nested (L.flag.band L.strong j 1).sub]
  have h := (d.proj M).skew d
  rw [M.symm,real_inner_comm] at h
  change ⟪M.P u,w⟫ = 0
  linarith

theorem derivative_commute (d : L.S.HasD e X v w) (g : H) (hg : L.S.T g v = v) :
    L.S.T g w = w := by
  have hd := (L.S.T g).hasFDerivAt.comp_hasDerivAt 0 d
  refine HasDerivAt.unique ?_ d
  have he : (L.S.T g) ∘ (fun t : ℝ => L.S.T (e.exp (t • X)) v) =
      fun t : ℝ => L.S.T (e.exp (t • X)) v :=
    funext fun _ => (L.swap _ _ v).trans (by rw [hg])
  rwa [he] at hd

end Threshold.Strips.Law

end QINilpotent.PaperI
