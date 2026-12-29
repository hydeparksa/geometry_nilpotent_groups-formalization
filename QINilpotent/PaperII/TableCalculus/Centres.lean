module

public import QINilpotent.PaperII.TableCalculus.Five

/-! The multidegrees of the zero internal weight in the five systems. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem null_multiple (h : ∀ i, mark A i δ = 0) (j : ℤ) (i : Option ι) :
    mark A i (j • δ) = 0 := by rw [mark_zsmul,h,mul_zero]

def midA (j : ℤ) := j • tuple 1 ![1,1]

@[simp] theorem midA_none (j : ℤ) : midA j none = j := by simp [midA]

theorem nullA (j : ℤ) : ∀ i, mark aTwo i (midA j) = 0 :=
  null_multiple (δ := tuple 1 ![1,1]) (by decide) j

theorem zeroA (j : ℤ) : InternalZero aTwo (midA j) := fun _ => nullA j _

theorem peakA : offset (midA 1) ![1,1] = unit none := by decide

def midS (j : ℤ) := j • tuple 1 ![2,1]

@[simp] theorem midS_none (j : ℤ) : midS j none = j := by simp [midS]

theorem nullS (j : ℤ) : ∀ i, mark gShort i (midS j) = 0 :=
  null_multiple (δ := tuple 1 ![2,1]) (by decide) j

theorem zeroS (j : ℤ) : InternalZero gShort (midS j) := fun _ => nullS j _

theorem peakS : offset (midS 1) ![2,1] = unit none := by decide

def midL (j : ℤ) := j • tuple 1 ![3,2]

@[simp] theorem midL_none (j : ℤ) : midL j none = j := by simp [midL]

theorem nullL (j : ℤ) : ∀ i, mark gLong i (midL j) = 0 :=
  null_multiple (δ := tuple 1 ![3,2]) (by decide) j

theorem zeroL (j : ℤ) : InternalZero gLong (midL j) := fun _ => nullL j _

theorem peakL : offset (midL 1) ![3,2] = unit none := by decide

def midB := tuple 2 ![1,2,3]

theorem zeroB : InternalZero bThree midB := by unfold InternalZero; decide

theorem normB : bThreeScale.norm midB = 2 := by decide

def midC (j : ℤ) := j • tuple 1 ![1,2,1]

@[simp] theorem midC_none (j : ℤ) : midC j none = j := by simp [midC]

theorem nullC (j : ℤ) : ∀ i, mark cThree i (midC j) = 0 :=
  null_multiple (δ := tuple 1 ![1,2,1]) (by decide) j

theorem zeroC (j : ℤ) : InternalZero cThree (midC j) := fun _ => nullC j _

theorem peakC : offset (midC 1) ![1,2,1] = unit none := by decide

end Table

end QINilpotent.PaperII.Higher
