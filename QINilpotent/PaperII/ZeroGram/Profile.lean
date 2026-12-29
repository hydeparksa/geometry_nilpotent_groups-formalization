module

public import QINilpotent.PaperII.ZeroGram.Comparison

/-! A non-zero weight table and its simple neighbours of the zero weight. -/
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

structure Profile (A : Serre.Datum (Option ι)) (σ : (Option ι → ℤ) → Prop)
    (δ : Option ι → ℤ) (R : Finset (ι → ℤ)) : Prop where
  height : 0 < δ none
  centre : InternalZero A δ
  lower : Table.Full σ δ R
  upper : ∀ ⦃v⦄, σ (offset δ v) → v = 0 ∨ v ∈ R
  real : ∀ ⦃v⦄, σ (offset δ v) → v ≠ 0 → Serre.RealDegree A (offset δ v)

structure Neighbours (R : Finset (ι → ℤ)) (N : Finset ι) : Prop where
  simple : ∀ i, Serre.unit i ∈ R ↔ i ∈ N
  reduced : ∀ i, Serre.unit i + Serre.unit i ∉ R
  apart : ∀ i j, i ≠ j → Serre.unit i - Serre.unit j ∉ R

namespace Profile
variable (p : Profile A σ δ R) (n : Neighbours R N)

omit [Fintype ι] in
theorem single (δ : Option ι → ℤ) (o : ι) :
    offset δ (Serre.unit o) = δ - Serre.unit (some o) := by
  funext i; cases i <;> simp [Serre.unit,Pi.single_apply]

omit [Fintype ι] in
theorem one_ne (o : ι) : Serre.unit o ≠ 0 :=
  fun k => by simpa [Serre.unit] using congrFun k o

include p n

theorem near (o : ι) : σ (δ - Serre.unit (some o)) ↔ o ∈ N := by
  rw [← single,← n.simple]
  exact ⟨fun h => (p.upper h).resolve_left (one_ne o),p.lower _⟩

theorem real_near (k : o ∈ N) : Serre.RealDegree A (δ - Serre.unit (some o)) := by
  rw [← single]
  exact p.real (p.lower _ ((n.simple o).mpr k)) (one_ne o)

theorem no_double (o : ι) : ¬ σ (δ - Serre.unit (some o) - Serre.unit (some o)) := by
  have t : offset δ (Serre.unit o + Serre.unit o) =
      δ - Serre.unit (some o) - Serre.unit (some o) := by
    funext j
    cases j <;> simp [Serre.unit,Pi.single_apply,sub_add_eq_sub_sub]
  rw [← t]
  intro k
  have g := (p.upper k).resolve_right (n.reduced o)
  simpa [Serre.unit] using congrFun g o

theorem no_difference (h : o ≠ l) :
    ¬ σ (δ - Serre.unit (some o) + Serre.unit (some l)) := by
  rw [← single,← offset_shift]
  intro k
  have g := (p.upper k).resolve_right (n.apart _ _ h)
  simpa [Serre.unit,h,h.symm] using congrFun g o

end Profile

end QINilpotent.PaperII.Higher
