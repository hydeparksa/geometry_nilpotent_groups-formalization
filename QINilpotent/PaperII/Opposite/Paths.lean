module

public import QINilpotent.PaperII.Opposite.Path

/-! Explicit palindromic paths for the five rows. -/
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

namespace Table

theorem oppositeA : Opposite aTwo (midA 2) := by
  have h0 := Descent.start (A := aTwo)
  have h1 := h0.one 0 (by decide)
  have h2 := h1.two 1 (by decide)
  have h3 := h2.one 0 (by decide)
  have p : Palindrome aTwo [] := .empty
  exact h3.completes (by decide) ((p.around 1).around 0)

theorem oppositeS : Opposite gShort (midS 2) := by
  have h0 := Descent.start (A := gShort)
  have h1 := h0.one 0 (by decide)
  have h2 := h1.one 1 (by decide)
  have h3 := h2.two 0 (by decide)
  have h4 := h3.one 1 (by decide)
  have h5 := h4.one 0 (by decide)
  have p : Palindrome gShort [] := .empty
  exact h5.completes (by decide) (((p.around 0).around 1).around 0)

theorem oppositeL : Opposite gLong (midL 2) := by
  have h0 := Descent.start (A := gLong)
  have h1 := h0.one 1 (by decide)
  have h2 := h1.three 0 (by decide)
  have h3 := h2.two 1 (by decide)
  have h4 := h3.three 0 (by decide)
  have h5 := h4.one 1 (by decide)
  have p : Palindrome gLong [] := .empty
  exact h5.completes (by decide) (((((p.around 1).around 0).around 0).around 0).around 1)

theorem oppositeC : Opposite cThree (midC 2) := by
  have h0 := Descent.start (A := cThree)
  have h1 := h0.one 1 (by decide)
  have h2 := h1.one 0 (by decide)
  have h3 := h2.one 2 (by decide)
  have h4 := h3.two 1 (by decide)
  have h5 := h4.one 2 (by decide)
  have h6 := h5.one 0 (by decide)
  have h7 := h6.one 1 (by decide)
  have p : Palindrome cThree [] := .empty
  exact h7.completes (by decide) ((((p.around 1).around 2).around 0).around 1)

theorem oppositeB : Opposite bThree midB := by
  have h0 := Descent.start (A := bThree)
  have h1 := h0.one 2 (by decide)
  have h2 := h1.one 1 (by decide)
  have h3 := h2.one 0 (by decide)
  have h4 := h3.one 2 (by decide)
  have h5 := h4.one 1 (by decide)
  have h6 := h5.one 2 (by decide)
  have p : Palindrome bThree [2,0] := .swap _ _ (by decide)
  exact h6.completes (by decide) ((p.around 1).around 2)

end Table

end QINilpotent.PaperII.Higher
