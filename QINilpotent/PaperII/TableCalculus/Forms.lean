module

public import QINilpotent.PaperII.TableCalculus.Centres

/-! The four internal integral quadratic forms and the full spin form. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Set LieAlgebra
open Serre

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {A : Datum (Option ι)}
    {δ a b : Option ι → ℤ} {u v w : ι → ℤ} {o l : ι} {j k : ℤ}
    {σ : (Option ι → ℤ) → Prop}

namespace Table

def qa (u v : ℤ) := 2 * (u^2 - u*v + v^2)
def qg (u v : ℤ) := 2 * (u^2 - 3*u*v + 3*v^2)
def qc (u v w : ℤ) := u^2 + (v-u)^2 + (2*w-v)^2
def qb (u v w : ℤ) := 2 * (u^2 + (v-u)^2 + (w-v)^2)

theorem formA (v : Fin 2 → ℤ) :
    aTwoScale.norm (tuple 0 v) = qa (v 0) (v 1) := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_two,
    aTwoScale,aTwo,border,two,qa]
  ring

theorem formS (v : Fin 2 → ℤ) :
    gShortScale.norm (tuple 0 v) = qg (v 0) (v 1) := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_two,
    gShortScale,gShort,border,two,qg]
  ring

theorem formL (v : Fin 2 → ℤ) :
    gLongScale.norm (tuple 0 v) = qg (v 0) (v 1) := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_two,
    gLongScale,gLong,border,two,qg]
  ring

theorem formB (v : Fin 3 → ℤ) :
    bThreeScale.norm (tuple 0 v) = qb (v 0) (v 1) (v 2) := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_three,
    bThreeScale,bThree,border,three,qb]
  ring

theorem formC (v : Fin 3 → ℤ) :
    cThreeScale.norm (tuple 0 v) = qc (v 0) (v 1) (v 2) := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_three,
    cThreeScale,cThree,border,three,qc]
  ring

theorem spin_form (a : Option (Fin 3) → ℤ) :
    2 * bThreeScale.norm a =
      (a none - 2 * a (some 0))^2 + (a none + 2 * a (some 0) - 2 * a (some 1))^2 +
      (a none + 2 * a (some 1) - 2 * a (some 2))^2 + a none ^ 2 := by
  norm_num [IntegralScale.norm,mark,Datum.entry,Fintype.sum_option,Fin.sum_univ_three,
    bThreeScale,bThree,border,three]
  ring

end Table

end QINilpotent.PaperII.Higher
