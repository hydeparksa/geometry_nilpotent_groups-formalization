module

public import QINilpotent.PaperII.SerreQuotient.Conclusion
public import QINilpotent.PaperII.SerreForm.Comparison

/-! The map from the enlarged presentation into the semidirect sum of a Lie algebra with its derivations. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {A : Datum (Option ι)}
    {x y : L} {F : ι → LieDerivation K L L} {b c : ℤ} {i j : ι}
    {d : Option ι → ℤ} {p : Positive K A}

structure Placement (A : Datum (Option ι)) (x : L) (F : ι → LieDerivation K L L) : Prop where
  old : ∀ i j, i ≠ j → iter (F i) (A.bond (some i) (some j) + 1) (F j) = 0
  column : ∀ i, ((F i).toLinearMap ^ (A.bond (some i) none + 1)) x = 0
  row : ∀ i, iter x (A.bond none (some i)) (F i x) = 0

namespace Placement

abbrev identity (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L] :
    LieDerivation K L L →ₗ⁅K⁆ LieDerivation K L L := LieHom.id

def images (x : L) (F : ι → LieDerivation K L L) :
    Option ι → L ⋊⁅identity K L⁆ LieDerivation K L L
  | none => inl _ x
  | some i => inr _ (F i)

variable (t : Placement A x F)
include t

theorem satisfies : Satisfies A (images x F) := by
  intro i j v
  cases i <;> cases j
  · exact (v rfl).elim
  · rename_i j
    rw [images,images,left_power,identity,LieHom.id_apply,t.row,map_zero,neg_zero]
  · rename_i i
    rw [images,images,right_power,identity,LieHom.id_apply,t.column,map_zero]
  rename_i i j
  rw [images,images,← map_iter,t.old i j (fun e => v (congrArg some e)),map_zero]

noncomputable def hom := lift K t.satisfies

theorem extra : t.hom (gen K A none) = inl (identity K L) x := lift_gen t.satisfies none

theorem simple (i : ι) : t.hom (gen K A (some i)) = inr (identity K L) (F i) :=
  lift_gen t.satisfies (some i)

end Placement

end QINilpotent.PaperII.Serre
