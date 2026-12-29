module

public import QINilpotent.PaperII.FiniteSelection.Adjoint

/-! The two G₂ rows use the same height on internal weights. Subtraction of the Carnot part is integral in both rows. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre Table



def shortCut : Ramp (Fin 2) := ⟨3,![1,1]⟩
def longCut : Ramp (Fin 2) := ⟨5,![1,1]⟩

inductive TripleRow : Datum (Option (Fin 2)) → Ramp (Fin 2) → (Fin 2 → ℤ) → Prop
  | short : TripleRow gShort shortCut ![2,1]
  | long : TripleRow gLong longCut ![3,2]

def internal (θ : Fin 2 → ℤ) : (Option (Fin 2) → ℤ) →+ (Fin 2 → ℤ) where
  toFun a i := a none * θ i - a (some i)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [add_mul]; ring

def centre (θ : Fin 2 → ℤ) (j : ℤ) := j • tuple 1 θ

@[simp] theorem centre_none (θ : Fin 2 → ℤ) (j : ℤ) : centre θ j none = j := by simp [centre]

@[simp] theorem internal_offset (θ : Fin 2 → ℤ) (j : ℤ) (v : Fin 2 → ℤ) :
    internal θ (offset (centre θ j) v) = v := by
  ext i
  change offset (centre θ j) v none * θ i - offset (centre θ j) v (some i) = v i
  simp [centre]

@[simp] theorem internal_centre (θ : Fin 2 → ℤ) (j : ℤ) : internal θ (centre θ j) = 0 := by
  simpa only [offset_zero] using internal_offset θ j 0

variable {A : Datum (Option (Fin 2))} {p : Ramp (Fin 2)} {θ v : Fin 2 → ℤ}
    {σ : (Option (Fin 2) → ℤ) → Prop} {a b : Option (Fin 2) → ℤ} {j : ℤ}
    {F₀ F₁ : Finset (Option (Fin 2) → ℤ)}
namespace TripleRow
variable (d : TripleRow A p θ)
include d

theorem dominant : 0 < p.slope ∧ ∀ o, 0 < p.height o := by cases d <;> decide

theorem score (a : Option (Fin 2) → ℤ) :
    p.score a = internal θ a 0 + internal θ a 1 := by
  change p.score a = a none * θ 0 - a (some 0) + (a none * θ 1 - a (some 1))
  cases d <;> norm_num [Ramp.score,shortCut,longCut,Fin.sum_univ_two] <;> ring

theorem detects (h : 0 < p.score a) : ∃ o, mark A (some o) a ≠ 0 := by
  by_contra! w
  have t := w 0
  have v := w 1
  cases d <;> norm_num [Ramp.score,shortCut,longCut,mark,Datum.entry,Fintype.sum_option,
    gShort,gLong,border,two,Fin.sum_univ_two] at h t v <;> omega

end TripleRow

end QINilpotent.PaperII.Higher
