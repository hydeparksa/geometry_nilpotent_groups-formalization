module

public import QINilpotent.PaperI.TraceRows.Basic

/-! A common orthonormal frame for the passive forms in Paper I §§12–13. Coordinates on the quotient are rows on the original space, so no choice of quotient norm is involved. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}

def Reduced (T : Triple U ℝ) :=
  ∀ r ∈ radical T, ∀ v, ∀ s ∈ radical T, T.T r v s = 0

theorem Reduced.rrl (h : Reduced T) {r s : U} (hr : r ∈ radical T) (hs : s ∈ radical T)
    (v : U) : T.T r s v = 0 := by
  rw [T.skew,h r hr v s hs,neg_zero]

theorem Reduced.lrr (h : Reduced T) {r s : U} (v : U) (hr : r ∈ radical T)
    (hs : s ∈ radical T) : T.T v r s = 0 := by
  have b := T.cyclic v r s
  rw [h.rrl hr hs v,h s hs v r hr,add_zero,add_zero] at b
  exact b

structure Frame (T : Triple U ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  e : ι → U
  x : ι → Dual ℝ U
  eval : ∀ i j, x i (e j) = if i = j then 1 else 0
  vanish : ∀ i v, v ∈ radical T → x i v = 0
  span : ∀ v, v - ∑ i, x i v • e i ∈ radical T
  d : U
  passive : d ∈ T.first
  unit : ∀ i j, T.T (e i) (e j) d = if i = j then 1 else 0
  diagonal : ∀ s ∈ T.first, ∀ i j, i ≠ j → T.T (e i) (e j) s = 0
  commute : ∀ s ∈ T.first, ∀ r ∈ radical T, ∀ i j,
    (T.T (e i) (e i) s - T.T (e j) (e j) s) * T.T (e i) (e j) r = 0

end QINilpotent.PaperI.Transport
