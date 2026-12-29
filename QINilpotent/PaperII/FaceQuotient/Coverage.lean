module

public import QINilpotent.PaperII.FaceQuotient.Universal

/-! Away from the indicated central multidegree every possible non-zero slice is a line and survives. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Serre.Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}
    {r : List ι}
    {R : Finset (ι → ℤ)} {N : Finset ι}

open Serre

def Covered (A : Datum (Option ι)) (σ : (Option ι → ℤ) → Prop) (j : ℤ)
    (δ : Option ι → ℤ) :=
  ∀ ⦃b⦄, b none = j → upstairs A b → b ≠ δ → σ b ∧ RealDegree A b

theorem Profile.covers (p : Profile A σ δ R) (k : δ none = j)
    (u : ∀ ⦃v⦄, upstairs A (offset δ v) → v = 0 ∨ v ∈ R) : Covered A σ j δ := by
  intro b t g h
  obtain ⟨v,rfl⟩ := offset_exists (t.trans k.symm)
  have f : v ≠ 0 := fun l => h (by rw [l,offset_zero])
  have m := p.lower v ((u g).resolve_left f)
  exact ⟨m,p.real m f⟩

namespace Table

theorem coverA {σ : (Option (Fin 2) → ℤ) → Prop}
    (p : Profile aTwo σ (midA j) rootsA) : Covered aTwo σ j (midA j) :=
  p.covers (midA_none j) (fun _ t => allowedA (universal _) t)

theorem coverS {σ : (Option (Fin 2) → ℤ) → Prop}
    (p : Profile gShort σ (midS j) shortG) (k : ¬3 ∣ j) : Covered gShort σ j (midS j) :=
  p.covers (midS_none j) (fun _ t => onlyShortG (universal _) t k)

theorem coverL {σ : (Option (Fin 2) → ℤ) → Prop}
    (p : Profile gLong σ (midL j) rootsG) : Covered gLong σ j (midL j) :=
  p.covers (midL_none j) (fun _ t => allowedL (universal _) t)

theorem coverC1 {σ : (Option (Fin 3) → ℤ) → Prop}
    (p : Profile cThree σ (midC 1) shortC) : Covered cThree σ 1 (midC 1) :=
  p.covers (midC_none 1) (fun _ t => onlyShortC (universal _) t (by decide))

theorem coverC2 {σ : (Option (Fin 3) → ℤ) → Prop}
    (p : Profile cThree σ (midC 2) rootsC) : Covered cThree σ 2 (midC 2) :=
  p.covers (midC_none 2) (fun _ t => allowedC (universal _) t)

theorem coverB1 {σ : (Option (Fin 3) → ℤ) → Prop}
    (p : ∀ a ∈ spin, σ a ∧ RealDegree bThree a) : Covered bThree σ 1 0 :=
  fun a h k _ => p a ((allowedSpin (universal _) k).resolve_right (by omega))

theorem coverB2 {σ : (Option (Fin 3) → ℤ) → Prop}
    (p : Profile bThree σ midB vecB) : Covered bThree σ 2 midB :=
  p.covers rfl (fun _ t => allowedB (universal _) t)

end Table

end QINilpotent.PaperII.Higher
