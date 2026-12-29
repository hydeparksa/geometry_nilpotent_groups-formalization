module

public import Mathlib.Algebra.Lie.SerreConstruction
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Paper II §13, split:root. The positive Serre algebra, with the negative off-diagonal entries recorded as natural numbers. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {i j k : ι} {x y z : L} {n m : ℕ} {a b : ℤ}

structure Datum (ι : Type*) where
  bond : ι → ι → ℕ
  zero : ∀ i j, bond i j = 0 → bond j i = 0

def Datum.entry [DecidableEq ι] (A : Datum ι) (i j : ι) : ℤ :=
  if i = j then 2 else -(A.bond i j : ℤ)

def iter (x : L) : ℕ → L → L
  | 0, y => y
  | n+1, y => ⁅x,iter x n y⁆

@[simp] theorem iter_zero (x y : L) : iter x 0 y = y := rfl
theorem iter_step (x y : L) (n : ℕ) : iter x (n+1) y = ⁅x,iter x n y⁆ := rfl

theorem map_iter {N : Type*} [LieRing N] [LieAlgebra K N] (f : L →ₗ⁅K⁆ N)
    (x y : L) (n : ℕ) : f (iter x n y) = iter (f x) n (f y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_step,iter_step,f.map_lie,ih]

def Satisfies (A : Datum ι) (v : ι → L) :=
  ∀ i j, i ≠ j → iter (v i) (A.bond i j + 1) (v j) = 0

variable (K) (A : Datum ι)

def relations : Set (FreeLieAlgebra K ι) :=
  {z | ∃ i j, i ≠ j ∧ iter (FreeLieAlgebra.of K i) (A.bond i j + 1)
    (FreeLieAlgebra.of K j) = z}

noncomputable def ideal : LieIdeal K (FreeLieAlgebra K ι) :=
  LieSubmodule.lieSpan K (FreeLieAlgebra K ι) (relations K A)

noncomputable abbrev Positive := FreeLieAlgebra K ι ⧸ ideal K A

noncomputable def gen (i : ι) : Positive K A :=
  (ideal K A).mkQ (FreeLieAlgebra.of K i)

theorem serre : Satisfies A (gen K A) := by
  intro i j h
  unfold gen
  rw [← map_iter,LieIdeal.mkQ_eq_zero]
  exact LieSubmodule.subset_lieSpan (s := relations K A) ⟨i,j,h,rfl⟩

end QINilpotent.PaperII.Serre
