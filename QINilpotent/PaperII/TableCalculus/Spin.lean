module

public import QINilpotent.PaperII.TableCalculus.Layers

/-! All eight sign patterns occur already in the first layer. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem firstB {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    (u : σ (unit none)) : ∀ a ∈ spin, σ a := by
  classical
  by_contra! h
  obtain ⟨a,m,n⟩ := h
  obtain ⟨w,b,l⟩ := Finset.exists_min_image (spin.filter fun z => ¬ σ z)
    (fun z => ∑ i, z i) ⟨a,Finset.mem_filter.mpr ⟨m,n⟩⟩
  obtain ⟨k,d⟩ := Finset.mem_filter.mp b
  have t : ∀ v ∈ spin, v ≠ unit none →
      ∃ i, 0 < mark bThree (some i) v ∧ reflect bThree (some i) v ∈ spin := by decide
  obtain ⟨i,p,f⟩ := t w k (by rintro rfl; exact d u)
  have q : ¬ σ (reflect bThree (some i) w) := fun r => d (by simpa using s.turn r i)
  have g : height w ≤ height (reflect bThree (some i) w) := l _ (Finset.mem_filter.mpr ⟨f,q⟩)
  rw [height_reflect] at g
  omega

end Table

end QINilpotent.PaperII.Higher
