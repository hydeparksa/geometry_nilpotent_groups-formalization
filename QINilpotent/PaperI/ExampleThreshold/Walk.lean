module

public import QINilpotent.PaperI.ExampleThreshold.Indices

/-! Combining the two horizontal coefficients gives the prescribed planar walk plus a convergent vector. Hence one fixed sequence of cuts realises all the shears. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace
open Threshold (radius radius_one)

open Threshold.Walk (walk Visits)

theorem walk_eq (P : Schedule) (n : ℕ) :
    stride • walk P.a P.d n =
      ((∑ i ∈ Finset.range n, stride * P.a i * (mat (P.d i) X).1.1),
       (∑ i ∈ Finset.range n, stride * P.a i * (mat (P.d i) Y).1.1)) := by
  induction n with
  | zero => simp [walk]; rfl
  | succ n h =>
    rw [walk,Finset.sum_range_succ,smul_add,← walk,h,← Turn.row,smul_smul,
      Finset.sum_range_succ,Finset.sum_range_succ]
    rfl

namespace Law
variable {P : Schedule} (L : Law P)


variable {z : ℕ → Values Plane (Hilbert L.μ)} (hz : L.PlainAt z)

include hz

theorem walk_identity (j : ℕ) :
    Threshold.Contact.horizontal (L.change.qseq O z j) - stride • walk P.a P.d (count j) =
      (L.remainder X j,L.remainder Y j) := by
  rw [Threshold.Contact.horizontal,L.corrected hz X rfl (active j),
    L.corrected hz Y rfl (active j),walk_eq]
  ext <;> simp

theorem walk_limit :
    ∃ b : Plane, Tendsto (fun n => Threshold.Contact.horizontal (L.change.qseq O z (J n)) -
      stride • walk P.a P.d n) atTop (𝓝 b) := by
  obtain ⟨x,hx⟩ := L.correction X
  obtain ⟨y,hy⟩ := L.correction Y
  refine ⟨(x,y),((hx.comp large).prodMk_nhds (hy.comp large)).congr' ?_⟩
  filter_upwards [hit] with n hn
  simpa only [hn,Function.comp_apply] using! (L.walk_identity hz (J n)).symm

theorem every (h : Visits P.a P.d) :
    Threshold.Contact.Every (L.change.qseq O z) ∧ Threshold.Contact.Different L.T.S L.family.θ ∧
      L.family.F.Least e L.T.S ⊤ := by
  obtain ⟨_,conv⟩ := L.walk_limit hz
  exact Threshold.Contact.all_shears L.marked L.identity L.T.common hz h stride_neg.ne large conv

end Law

end QINilpotent.PaperI.Examples.Pulse
