module

public import QINilpotent.PaperII.TableCalculus.Short

/-! Forced weights for the first two layers, given a non-zero internal weight in layer two. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem firstA {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support aTwo σ)
    (u : σ (unit none)) : Full σ (midA 1) rootsA := by
  have t : σ (offset (midA 1) ![1,1]) := by rwa [peakA]
  exact orbitA.all s (zeroA 1) orbitA.mem t

theorem firstS {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gShort σ)
    (u : σ (unit none)) : Full σ (midS 1) shortG := by
  have t : σ (offset (midS 1) ![2,1]) := by rwa [peakS]
  exact orbitS.all s (zeroS 1) orbitS.mem t

theorem firstL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    (u : σ (unit none)) : Full σ (midL 1) rootsG := by
  have t : σ (offset (midL 1) ![3,2]) := by rwa [peakL]
  have b := fullShortL s (j := 1) ⟨_,t,by decide⟩
  have k := orbitL.all s (zeroL 1) orbitL.mem t
  exact fun v m => (Finset.mem_union.mp m).elim (b v) (k v)

theorem firstC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    (u : σ (unit none)) : Full σ (midC 1) shortC := by
  have t : σ (offset (midC 1) ![1,2,1]) := by rwa [peakC]
  exact orbitC.all s (zeroC 1) orbitC.mem t

theorem fullL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    (u : Noncentral σ (midL 2)) : Full σ (midL 2) rootsG := by
  have b := fullShortL s u
  have k := secondLongL s (b _ orbitLShort.mem)
  have f := orbitL.all s (zeroL 2) (by decide) k
  exact fun v m => (Finset.mem_union.mp m).elim (b v) (f v)

theorem fullC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    (u : Noncentral σ (midC 2)) : Full σ (midC 2) rootsC := by
  have b := fullShortC s u
  have k := secondLongC s (b _ orbitC.mem)
  have f := orbitCLong.all s (zeroC 2) orbitCLong.mem k
  exact fun v m => (Finset.mem_union.mp m).elim (b v) (f v)

end Table

end QINilpotent.PaperII.Higher
