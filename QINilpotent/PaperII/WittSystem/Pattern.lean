module

public import QINilpotent.PaperII.WittPlane.Generate

/-! The two labels of an old simple root are its first coordinate and its coroot value on the first vector. They need not agree at a short root. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {J : Type*} [DecidableEq J]

structure Pattern (J : Type*) where
  A : Datum J
  mark : J → ℕ
  first : J → ℕ
  binary : ∀ i, first i = 0 ∨ first i = 1
  support : ∀ i, mark i = 0 ↔ first i = 0
  marked : ∃ i, mark i ≠ 0

namespace Pattern
variable (d : Pattern J)

def prepend (f g : J → ℕ) (h : ∀ i, f i = 0 ↔ g i = 0) : Datum (Option J) where
  bond i j := match i,j with
    | none,none => 0
    | none,some b => f b
    | some a,none => g a
    | some a,some b => d.A.bond a b
  zero i j := by
    cases i <;> cases j
    · exact id
    · exact (h _).mp
    · exact (h _).mpr
    exact d.A.zero _ _

def larger : Pattern (Option J) where
  A := d.prepend d.first d.mark (fun i => (d.support i).symm)
  mark := fun i => if i.isSome then 0 else 1
  first := fun i => if i.isSome then 0 else 1
  binary i := by cases i <;> simp
  support i := Iff.rfl
  marked := ⟨none,one_ne_zero⟩

def finalMatrix (q m : ℕ) (h : q*m = 2) : Datum (Option J) :=
  d.prepend (fun i => m * d.first i) (fun i => q * d.mark i) (by
    intro i
    have p : q ≠ 0 := by intro z; simp [z] at h
    have b : m ≠ 0 := by intro z; simp [z] at h
    simp [p,b,d.support i])

omit [DecidableEq J] in
theorem final_row {q m : ℕ} (h : q*m = 2) :
    Row (d.finalMatrix q m h) none m := by
  rintro ⟨_|i,a⟩ t
  · exact (a rfl).elim
  change q * d.mark i ≠ 0 at t
  change m * d.first i = m
  rcases d.binary i with e|e
  · exact (t (by rw [(d.support i).mpr e,mul_zero])).elim
  rw [e,mul_one]

theorem larger_old (i j : J) : d.larger.A.entry (some i) (some j) = d.A.entry i j := by
  simp [Datum.entry,larger,prepend]

theorem larger_row (i : J) : d.larger.A.entry none (some i) = -(d.first i : ℤ) := rfl
theorem larger_column (i : J) : d.larger.A.entry (some i) none = -(d.mark i : ℤ) := rfl

end Pattern

end QINilpotent.PaperII.Witt
