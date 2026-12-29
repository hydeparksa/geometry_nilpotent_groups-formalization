module

public import QINilpotent.PaperII.Absolute.Projection

/-! Highest labels and ascent tests for the five second layers. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Serre.Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}
    {r : List ι}
    {R : Finset (ι → ℤ)} {N : Finset ι}

open Serre

structure HighestLabel (A : Datum (Option ι)) (R : Finset (ι → ℤ)) (v : ι → ℤ)
    (q : ι → ℕ) : Prop where
  mem : v ∈ R
  nonzero : v ≠ 0
  label : ∀ i, projected A i v = (q i : ℤ)
  peak : ∀ i, v + unit i ≠ 0 ∧ v + unit i ∉ R
  ascent : ∀ w ∈ R, w ≠ v → ∃ i, projected A i w < 0 ∨
    (w + unit i ∈ R ∧ 0 < projected A i (w + unit i))

omit [Fintype ι] in
theorem offset_up (δ : Option ι → ℤ) (v : ι → ℤ) (o : ι) :
    offset δ (v + unit o) = offset δ v - unit (some o) := by
  have t := offset_shift δ (v + unit o) o
  rw [add_sub_cancel_right] at t
  exact eq_sub_of_add_eq t.symm

namespace Table

theorem labelA : HighestLabel aTwo rootsA ![1,1] ![1,1] :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem labelS : HighestLabel gShort shortG ![2,1] ![1,0] :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem labelL : HighestLabel gLong rootsG ![3,2] ![0,1] :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem labelB : HighestLabel bThree vecB ![1,1,1] ![1,0,0] :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem labelC : HighestLabel cThree rootsC ![2,2,1] ![2,0,0] :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

end Table

end QINilpotent.PaperII.Higher
