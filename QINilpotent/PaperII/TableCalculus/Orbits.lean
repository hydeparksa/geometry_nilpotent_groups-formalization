module

public import QINilpotent.PaperII.TableCalculus.Maximum

/-! All short weights form a single orbit, as do all long weights. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

theorem orbitA : Peak aTwo rootsA ![1,1] :=
  ⟨by decide,by decide⟩

theorem orbitS : Peak gShort shortG ![2,1] :=
  ⟨by decide,by decide⟩

theorem orbitSLong : Peak gShort longG ![3,2] :=
  ⟨by decide,by decide⟩

theorem orbitLShort : Peak gLong shortG ![2,1] :=
  ⟨by decide,by decide⟩

theorem orbitL : Peak gLong longG ![3,2] :=
  ⟨by decide,by decide⟩

theorem orbitB : Peak bThree vecB ![1,1,1] :=
  ⟨by decide,by decide⟩

theorem orbitC : Peak cThree shortC ![1,2,1] :=
  ⟨by decide,by decide⟩

theorem orbitCLong : Peak cThree longC ![2,2,1] :=
  ⟨by decide,by decide⟩

end Table

end QINilpotent.PaperII.Higher
