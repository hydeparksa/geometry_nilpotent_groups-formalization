module

public import QINilpotent.PaperII.ZeroGram.Dimensions

/-! Only simple roots of the correct length contribute to the zero multiplicity. -/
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

namespace Table

theorem neighbours_rootsA : Neighbours rootsA ({0,1} : Finset (Fin 2)) :=
  ⟨by decide,by decide,by decide⟩

theorem neighbours_shortG : Neighbours shortG ({0} : Finset (Fin 2)) :=
  ⟨by decide,by decide,by decide⟩

theorem neighbours_rootsG : Neighbours rootsG ({0,1} : Finset (Fin 2)) :=
  ⟨by decide,by decide,by decide⟩

theorem neighbours_vecB : Neighbours vecB ({2} : Finset (Fin 3)) :=
  ⟨by decide,by decide,by decide⟩

theorem neighbours_shortC : Neighbours shortC ({0,1} : Finset (Fin 3)) :=
  ⟨by decide,by decide,by decide⟩

theorem neighbours_rootsC : Neighbours rootsC ({0,1,2} : Finset (Fin 3)) :=
  ⟨by decide,by decide,by decide⟩

end Table

end QINilpotent.PaperII.Higher
