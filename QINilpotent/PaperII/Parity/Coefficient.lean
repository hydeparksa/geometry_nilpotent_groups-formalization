module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

/-! Paper II §5, red:parity. Store one bidegree per basis vector. Multiplying
by a new Euler factor subtracts a translate of the coefficient function.
Integer indices allow shifts across the axes without a truncation convention. -/
@[expose] public section
namespace QINilpotent.PaperII.Parity
open Multiset

abbrev Degree := ℤ × ℤ

def factor (w : Degree) (f : ℤ → ℤ → ℤ) (i j : ℤ) :=
  f i j - f (i-w.1) (j-w.2)

instance commutes : LeftCommutative factor where
  left_comm a b f := by
    funext i j
    simp only [factor,sub_sub_sub_comm]
    rw [sub_right_comm i a.1 b.1,sub_right_comm j a.2 b.2]

def coeff (P : Multiset Degree) : ℤ → ℤ → ℤ :=
  P.foldr factor (fun i j => if i = 0 ∧ j = 0 then 1 else 0)

def Positive (P : Multiset Degree) := ∀ p ∈ P, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2

variable {P Q : Multiset Degree} {a b i j : ℤ}

theorem coeff_empty (i j : ℤ) : coeff 0 i j = if i = 0 ∧ j = 0 then 1 else 0 := rfl

theorem coeff_cons (p : Degree) (P : Multiset Degree) (i j : ℤ) :
    coeff (p ::ₘ P) i j = coeff P i j - coeff P (i-p.1) (j-p.2) := by
  rw [coeff,foldr_cons]
  rfl

theorem Positive.sub (h : Positive P) (k : Q ⊆ P) : Positive Q := fun p m => h p (k m)

theorem Positive.tail {p : Degree} (h : Positive (p ::ₘ P)) : Positive P :=
  fun q m => h q (mem_cons_of_mem m)

theorem Positive.head {p : Degree} (h : Positive (p ::ₘ P)) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 < p.1 + p.2 := h p (mem_cons_self _ _)

theorem Positive.bounds (h : Positive P) (nz : coeff P i j ≠ 0) :
    0 ≤ i ∧ 0 ≤ j ∧ i ≤ P.sum.1 ∧ j ≤ P.sum.2 := by
  induction P using Multiset.induction_on generalizing i j with
  | empty =>
    rw [coeff_empty] at nz
    simp at nz
    simp [nz.1,nz.2]
  | cons p P ih =>
    rw [coeff_cons] at nz
    rw [sum_cons,Prod.fst_add,Prod.snd_add]
    obtain ⟨x,y,_⟩ := h.head
    by_cases z : coeff P i j = 0
    · have a := ih h.tail (show coeff P (i-p.1) (j-p.2) ≠ 0 by omega)
      omega
    · have a := ih h.tail z
      omega

theorem Positive.outside (h : Positive P)
    (o : i < 0 ∨ j < 0 ∨ P.sum.1 < i ∨ P.sum.2 < j) : coeff P i j = 0 := by
  by_contra n
  have := h.bounds n
  omega

theorem Positive.constant (h : Positive P) : coeff P 0 0 = 1 := by
  induction P using Multiset.induction_on with
  | empty => rfl
  | cons p P ih =>
    have := h.head
    rw [coeff_cons,ih h.tail,h.tail.outside (by omega),sub_zero]

theorem Positive.weights (h : Positive P) : 0 ≤ P.sum.1 ∧ 0 ≤ P.sum.2 := by
  have b := h.bounds (show coeff P 0 0 ≠ 0 by rw [h.constant]; decide)
  exact ⟨b.2.2.1,b.2.2.2⟩

end QINilpotent.PaperII.Parity
