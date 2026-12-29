module

public import QINilpotent.PaperII.TableCalculus.Orbits

/-! A short weight forces a long one in the second layer of the two adjoint rows with unequal lengths. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem nextL : RealDegree gLong (offset (midL 2) ![3,1]) := by
  rw [show offset (midL 2) ![3,1] = reflect gLong none
      (reflect gLong (some 1)
      (reflect gLong none
      (reflect gLong (some 0)
      (unit (some 1))))) by decide]
  apply RealDegree.step
  apply RealDegree.step
  apply RealDegree.step
  apply RealDegree.step
  exact .simple _

theorem secondLongL {σ : (Option (Fin 2) → ℤ) → Prop} (s : Support gLong σ)
    (u : σ (offset (midL 2) ![2,1])) : σ (offset (midL 2) ![3,1]) := by
  refine s.lift (o := 0) u (realL s u (by decide)) (by decide) (by decide) nextL ?_
  exact (show ∀ i, 0 ≤ offset (midL 2) ![3,1] i from by decide)

theorem nextC : RealDegree cThree (offset (midC 2) ![2,2,1]) := by
  rw [show offset (midC 2) ![2,2,1] = reflect cThree none
      (reflect cThree (some 1)
      (unit (some 2))) by decide]
  apply RealDegree.step
  apply RealDegree.step
  exact .simple _

theorem secondLongC {σ : (Option (Fin 3) → ℤ) → Prop} (s : Support cThree σ)
    (u : σ (offset (midC 2) ![1,2,1])) : σ (offset (midC 2) ![2,2,1]) := by
  refine s.lift (o := 0) u (realC s u (by decide)) (by decide) (by decide) nextC ?_
  exact (show ∀ i, 0 ≤ offset (midC 2) ![2,2,1] i from by decide)

end Table

end QINilpotent.PaperII.Higher
