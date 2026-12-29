module

public import QINilpotent.PaperII.TableCalculus.Upper

/-! A long weight has degree divisible by three or two in the short-root systems. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem longS {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midS j) v)) (m : v ∈ longG) : 3 ∣ j := by
  have t : gShortScale.norm (offset (midS j) v) = 6 := by
    rw [lengthS]
    exact (show ∀ u ∈ longG, qg (u 0) (u 1) = 6 from by decide) v m
  have u := gShortScale.divisibility (s.occurs h) (by omega) none
  rw [t,offset_none,midS_none,show gShortScale.size none = 1 from rfl,one_mul] at u
  omega

theorem longC_even {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset (midC j) v)) (m : v ∈ longC) : 2 ∣ j := by
  have t : cThreeScale.norm (offset (midC j) v) = 4 := by
    rw [lengthC]
    exact (show ∀ u ∈ longC, qc (u 0) (u 1) (u 2) = 4 from by decide) v m
  have u := cThreeScale.divisibility (s.occurs h) (by omega) none
  rw [t,offset_none,midC_none,show cThreeScale.size none = 1 from rfl,one_mul] at u
  omega

theorem onlyShortG {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    {v : Fin 2 → ℤ} (h : σ (offset (midS j) v)) (n : ¬ 3 ∣ j) :
    v = 0 ∨ v ∈ shortG := by
  exact (allowedS s h).imp_right fun l =>
    (Finset.mem_union.mp l).resolve_right (fun k => n (longS s h k))

theorem onlyShortC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    {v : Fin 3 → ℤ} (h : σ (offset (midC j) v)) (n : ¬ 2 ∣ j) :
    v = 0 ∨ v ∈ shortC := by
  exact (allowedC s h).imp_right fun l =>
    (Finset.mem_union.mp l).resolve_right (fun k => n (longC_even s h k))

end Table

end QINilpotent.PaperII.Higher
