module

public import QINilpotent.PaperII.TableCalculus.Second

/-! In any layer, a non-zero internal weight forces the entire orbit of short weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

def Full (σ : (Option ι → ℤ) → Prop) (δ : Option ι → ℤ) (R : Finset (ι → ℤ)) :=
  ∀ v ∈ R, σ (offset δ v)

def Noncentral (σ : (Option ι → ℤ) → Prop) (δ : Option ι → ℤ) :=
  ∃ v, σ (offset δ v) ∧ v ≠ 0

theorem fullA {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support aTwo σ)
    (u : Noncentral σ (midA j)) : Full σ (midA j) rootsA := by
  obtain ⟨v,h,n⟩ := u
  exact orbitA.all s (zeroA j) ((allowedA s h).resolve_left n) h

theorem fullB {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support bThree σ)
    (u : Noncentral σ midB) : Full σ midB vecB := by
  obtain ⟨v,h,n⟩ := u
  exact orbitB.all s zeroB ((allowedB s h).resolve_left n) h

theorem fullShortL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    (u : Noncentral σ (midL j)) : Full σ (midL j) shortG := by
  obtain ⟨v,h,n⟩ := u
  rcases Finset.mem_union.mp ((allowedL s h).resolve_left n) with k|k
  · exact orbitLShort.all s (zeroL j) k h
  have b := orbitL.all s (zeroL j) k h ![3,1] (by decide)
  have f : σ (offset (midL j) ![2,1]) := s.sub (zeroL j) b 0 (by decide) (by decide)
  exact orbitLShort.all s (zeroL j) (by decide) f

theorem fullShortS {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    (u : Noncentral σ (midS j)) : Full σ (midS j) shortG := by
  obtain ⟨v,h,n⟩ := u
  rcases Finset.mem_union.mp ((allowedS s h).resolve_left n) with k|k
  · exact orbitS.all s (zeroS j) k h
  have b := orbitSLong.all s (zeroS j) k h ![3,1] (by decide)
  have f : σ (offset (midS j) ![2,1]) := s.sub (zeroS j) b 0 (by decide) (by decide)
  exact orbitS.all s (zeroS j) (by decide) f

theorem fullShortC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    (u : Noncentral σ (midC j)) : Full σ (midC j) shortC := by
  obtain ⟨v,h,n⟩ := u
  rcases Finset.mem_union.mp ((allowedC s h).resolve_left n) with k|k
  · exact orbitC.all s (zeroC j) k h
  have b := orbitCLong.all s (zeroC j) k h ![2,2,1] (by decide)
  have f : σ (offset (midC j) ![1,2,1]) := s.sub (zeroC j) b 0 (by decide) (by decide)
  exact orbitC.all s (zeroC j) (by decide) f

end Table

end QINilpotent.PaperII.Higher
