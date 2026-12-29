module

public import QINilpotent.PaperII.TableCalculus.Moves

/-! The five augmented Cartan matrices, in the order of the ordinary nodes in the manuscript. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

def border (v : ι → ℕ) (g : ι → ι → ℕ) : Option ι → Option ι → ℕ
  | none,none => 0
  | none,some i => v i
  | some i,none => v i
  | some i,some j => g i j

def two (p q : ℕ) := ![![0,p],![q,0]]

def three (p q : ℕ) := ![![0,1,0],![1,0,p],![0,q,0]]

def aTwo : Datum (Option (Fin 2)) where
  bond := border ![1,1] (two 1 1)
  zero := by decide

def aTwoScale : IntegralScale aTwo where
  size := tuple 1 ![1,1]
  positive := by decide
  symmetric := by decide

theorem aTwoBound : ∀ i, 2 * aTwoScale.size i ≤ 2 := by decide

def gShort : Datum (Option (Fin 2)) where
  bond := border ![1,0] (two 3 1)
  zero := by decide

def gShortScale : IntegralScale gShort where
  size := tuple 1 ![1,3]
  positive := by decide
  symmetric := by decide

theorem gShortBound : ∀ i, 2 * gShortScale.size i ≤ 6 := by decide

def gLong : Datum (Option (Fin 2)) where
  bond := border ![0,1] (two 3 1)
  zero := by decide

def gLongScale : IntegralScale gLong where
  size := tuple 3 ![1,3]
  positive := by decide
  symmetric := by decide

theorem gLongBound : ∀ i, 2 * gLongScale.size i ≤ 6 := by decide

def bThree : Datum (Option (Fin 3)) where
  bond := border ![0,0,1] (three 1 2)
  zero := by decide

def bThreeScale : IntegralScale bThree where
  size := tuple 1 ![2,2,1]
  positive := by decide
  symmetric := by decide

theorem bThreeBound : ∀ i, 2 * bThreeScale.size i ≤ 4 := by decide

def cThree : Datum (Option (Fin 3)) where
  bond := border ![0,1,0] (three 2 1)
  zero := by decide

def cThreeScale : IntegralScale cThree where
  size := tuple 1 ![1,1,2]
  positive := by decide
  symmetric := by decide

theorem cThreeBound : ∀ i, 2 * cThreeScale.size i ≤ 4 := by decide

end Table

end QINilpotent.PaperII.Higher
