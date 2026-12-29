module

public import QINilpotent.PaperII.TripleSelection.Orbits

/-! The sums of the three positive short and the three positive long roots are (4,2) and (6,4). The occurrence choices are independent of this parity. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre Table



def shortPos := shortG.filter fun v => 0 < v 0 + v 1
def longPos := longG.filter fun v => 0 < v 0 + v 1

theorem short_sum : (∑ v ∈ shortPos, v) = ![4,2] := by decide
theorem long_sum : (∑ v ∈ longPos, v) = ![6,4] := by decide

def combine (x y : Bool) : Finset (Fin 2 → ℤ) :=
  (if x then shortPos else ∅) ∪ (if y then longPos else ∅)

theorem combined_even : ∀ x y, ∀ i, Even ((∑ v ∈ combine x y, v) i) := by decide

variable {A : Datum (Option (Fin 2))} {p : Ramp (Fin 2)} {θ v : Fin 2 → ℤ}
    {σ : (Option (Fin 2) → ℤ) → Prop} {a b : Option (Fin 2) → ℤ} {j : ℤ}
    {F₀ F₁ : Finset (Option (Fin 2) → ℤ)}
namespace TripleRow
variable (d : TripleRow A p θ)
include d

theorem positives (s : Support A σ) (j : ℤ) :
    ∃ R : Finset (Fin 2 → ℤ), (∀ i, Even ((∑ v ∈ R, v) i)) ∧
      ∀ v, v ∈ R ↔ σ (offset (centre θ j) v) ∧ 0 < v 0 + v 1 := by
  classical
  let f := fun v => σ (offset (centre θ j) v)
  let x := decide (f ![2,1])
  let y := decide (f ![3,2])
  refine ⟨combine x y,combined_even x y,?_⟩
  intro v
  have t : v ∈ combine x y ↔
      (f ![2,1] ∧ v ∈ shortG ∧ 0 < v 0 + v 1) ∨ (f ![3,2] ∧ v ∈ longG ∧ 0 < v 0 + v 1) := by
    by_cases a : f ![2,1] <;> by_cases b : f ![3,2] <;>
      simp [combine,x,y,a,b,shortPos,longPos]
  rw [t]
  constructor
  · rintro (⟨h,m,g⟩|⟨h,m,g⟩)
    · exact ⟨(d.short_iff s j m).mpr h,g⟩
    exact ⟨(d.long_iff s j m).mpr h,g⟩
  rintro ⟨m,g⟩
  have n : v ≠ 0 := by rintro rfl; simp at g
  rcases Finset.mem_union.mp ((d.upper s m).resolve_left n) with k|k
  · exact .inl ⟨(d.short_iff s j k).mp m,k,g⟩
  exact .inr ⟨(d.long_iff s j k).mp m,k,g⟩

end TripleRow

end QINilpotent.PaperII.Higher
