module

public import QINilpotent.PaperII.TableCalculus.Forms

/-! The finite sets of possible non-zero internal weights. The odd spin layer uses multidegrees. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

def rootsA : Finset (Fin 2 → ℤ) :=
  {![1,0],![0,1],![1,1],![-1,0],
    ![0,-1],![-1,-1]}

def shortG : Finset (Fin 2 → ℤ) :=
  {![1,0],![1,1],![2,1],![-1,0],
    ![-1,-1],![-2,-1]}

def longG : Finset (Fin 2 → ℤ) :=
  {![0,1],![3,1],![3,2],![0,-1],
    ![-3,-1],![-3,-2]}

def shortC : Finset (Fin 3 → ℤ) :=
  {![1,0,0],![0,1,0],![1,1,0],![1,2,1],
    ![1,1,1],![0,1,1],![-1,0,0],![0,-1,0],
    ![-1,-1,0],![-1,-2,-1],![-1,-1,-1],![0,-1,-1]}

def longC : Finset (Fin 3 → ℤ) :=
  {![2,2,1],![0,2,1],![0,0,1],![-2,-2,-1],
    ![0,-2,-1],![0,0,-1]}

def vecB : Finset (Fin 3 → ℤ) :=
  {![1,1,1],![0,1,1],![0,0,1],![-1,-1,-1],
    ![0,-1,-1],![0,0,-1]}

def spin : Finset (Option (Fin 3) → ℤ) :=
  {tuple 1 ![0,0,0],tuple 1 ![0,0,1],tuple 1 ![0,1,1],
    tuple 1 ![0,1,2],tuple 1 ![1,1,1],tuple 1 ![1,1,2],
    tuple 1 ![1,2,2],tuple 1 ![1,2,3]}

def rootsG := shortG ∪ longG
def rootsC := shortC ∪ longC

theorem cards : rootsA.card = 6 ∧ shortG.card = 6 ∧ rootsG.card = 12 ∧
    shortC.card = 12 ∧ rootsC.card = 18 ∧ vecB.card = 6 ∧ spin.card = 8 := by decide

end Table

end QINilpotent.PaperII.Higher
