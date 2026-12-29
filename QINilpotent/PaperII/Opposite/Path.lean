module

public import QINilpotent.PaperII.TableCalculus.Spin

/-! The paths from a highest to a lowest weight can be chosen palindromic up to commuting middle letters. -/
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

inductive Descent (A : Serre.Datum (Option ι)) :
    List ι → (Option ι → ℤ) → Prop
  | start : Descent A [] (Serre.unit none)
  | one {r : List ι} {a : Option ι → ℤ} (o : ι) : Descent A r a → Serre.mark A (some o) a = -1 →
      Descent A (o :: r) (a + Serre.unit (some o))
  | two {r : List ι} {a : Option ι → ℤ} (o : ι) : Descent A r a → Serre.mark A (some o) a = -2 →
      Descent A (o :: o :: r) (a + Serre.unit (some o) + Serre.unit (some o))
  | three {r : List ι} {a : Option ι → ℤ} (o : ι) : Descent A r a → Serre.mark A (some o) a = -3 →
      Descent A (o :: o :: o :: r)
        (a + Serre.unit (some o) + Serre.unit (some o) + Serre.unit (some o))

inductive Palindrome (A : Serre.Datum (Option ι)) : List ι → Prop
  | empty : Palindrome A []
  | swap (o l : ι) : A.entry (some o) (some l) = 0 → Palindrome A [o,l]
  | around {r : List ι} (o : ι) : Palindrome A r → Palindrome A (o :: (r ++ [o]))

def Opposite (A : Serre.Datum (Option ι)) (δ : Option ι → ℤ) :=
  ∃ r, Descent A r (δ - Serre.unit none) ∧ Palindrome A r

theorem Descent.first (h : Descent A r a) : a none = 1 := by
  induction h <;> simp_all [Serre.unit]

theorem Descent.real (h : Descent A r a) : Serre.RealDegree A a := by
  induction h with
  | start => exact .simple _
  | one o _ t ih =>
    have l := ih.step (some o)
    rw [Serre.reflect,t,neg_neg,one_smul] at l
    exact l
  | two o _ t ih =>
    have l := ih.step (some o)
    rw [Serre.reflect,t,neg_neg,two_smul,← add_assoc] at l
    exact l
  | three o _ t ih =>
    have l := ih.step (some o)
    rw [Serre.reflect,t,neg_neg,show (3:ℤ) = 2+1 from rfl,add_smul,two_smul,
      one_smul,← add_assoc,← add_assoc] at l
    exact l

theorem Descent.completes (h : Descent A r a) (t : a = δ - Serre.unit none)
    (p : Palindrome A r) : Opposite A δ := ⟨r,t ▸ h,p⟩

end QINilpotent.PaperII.Higher
