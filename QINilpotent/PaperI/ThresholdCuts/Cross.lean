module

public import QINilpotent.PaperI.ThresholdCuts.Periods

/-! An invariant projection preserves periodicity and the absence of a constant mode. The pairing therefore has no cross-terms between distinct widths. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

variable {u : Hilbert L.μ}

theorem projected (M : Space L.S) (g : H) (hu : L.S.T g u = u) :
    L.S.T g (M.P u) = M.P u := by rw [← M.comm,hu]

theorem projected_mode (i : ℕ) (hu : L.S.T (e.exp (period R i • X)) u = u) :
    (L.flag.M 1).P u ∈ (L.modes i).W :=
  (L.modes_mem _ _).mpr ⟨(L.flag.M 1).mem _,L.projected _ _ hu⟩

theorem maps (i : ℕ) (M : Space L.S) : MapsTo M.P (L.modes i).W (L.modes i).W := by
  intro u hu
  obtain ⟨hm,hp⟩ := (L.modes_mem i u).mp hu
  refine (L.modes_mem _ _).mpr ⟨(L.one_mem _).mpr (fun y hy => ?_),L.projected _ _ hp⟩
  rw [← M.symm]
  exact ((L.one_mem _).mp hm) _ (fun t => L.projected M _ (hy t))

variable (ge : ∀ i, 1 ≤ R i) (irr : ∀ i j, i ≠ j → Irrational (R i / R j))
include ge irr

theorem cross_zero (j k i : ℕ) (ne : i ≠ k) (u v w : Hilbert L.μ)
    (hu : L.S.T (e.exp ((2*Real.pi*R k) • X)) u = u)
    (hv : L.S.T (e.exp ((2*Real.pi*R i) • X)) v = v) (d : L.S.HasD e X v w) :
    ⟪(L.standard j).P u,w⟫ = 0 := by
  have hw : w ∈ (L.modes i).W :=
    (L.modes_mem _ _).mpr ⟨L.derivative_mem d,L.derivative_commute d _ hv⟩
  rw [L.pair_eq _ _ d]
  exact (Submodule.mem_orthogonal _ _).mp (L.orth ge irr i k ne hw) _
    (L.maps k _ (L.projected_mode k hu))

end Threshold.Strips.Law

end QINilpotent.PaperI
