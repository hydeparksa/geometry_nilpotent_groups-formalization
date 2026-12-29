module

public import QINilpotent.PaperII.Neutral.Pile

/-! The slots of the positive frame in an elementary chain. -/
@[expose] public section
namespace QINilpotent.PaperII.Neutral
open Module Forms Homology
open scoped ContDiff

variable {L : Type*} {s n : ℕ}

def slot (n : ℕ) (j : Fin s) : Fin (n+s) := ⟨j.val, by omega⟩

theorem slot_inj (n : ℕ) : Function.Injective (slot (s := s) n) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (n+s)) h)

theorem nest_slot (u : Fin n → L) (p : Fin s → L) (j : Fin s) :
    nest u p (slot n j) = p j := by
  induction s with
  | zero => exact j.elim0
  | succ s ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ k => exact ih (Fin.tail p) k

open Function

theorem nest_update (u : Fin n → L) (p : Fin s → L) (j : Fin s) (x : L) :
    nest u (update p j x) = update (nest u p) (slot n j) x := by
  induction s with
  | zero => exact j.elim0
  | succ s ih =>
    cases j using Fin.cases with
    | zero =>
      rw [nest,Fin.tail_update_zero,update_self,nest]
      exact (Fin.update_cons_zero (α := fun _ : Fin (n+s+1) => L) (p 0) _ x).symm
    | succ k =>
      rw [nest,Fin.tail_update_succ,update_of_ne (Fin.succ_ne_zero _).symm,ih]
      exact Fin.cons_update (α := fun _ : Fin (n+s+1) => L) (p 0) _ _ _

variable [NormedAddCommGroup L] [NormedSpace ℝ L]

noncomputable def onFrame (u : Fin n → L) (a : Form L (n+s)) :
    L [⋀^Fin s]→ₗ[ℝ] ℝ where
  toFun p := a (nest u p)
  map_update_add' := by
    intro d p j x y
    rw [Subsingleton.elim d (instDecidableEqFin s)]
    simp only [nest_update,ContinuousAlternatingMap.map_update_add]
  map_update_smul' := by
    intro d p j r x
    rw [Subsingleton.elim d (instDecidableEqFin s)]
    simp only [nest_update,ContinuousAlternatingMap.map_update_smul,RingHom.id_apply]
  map_eq_zero_of_eq' := by
    intro p i j h ne
    exact a.map_eq_zero_of_eq _ ((nest_slot u p i).trans (h.trans (nest_slot u p j).symm))
      (fun e => ne (slot_inj n e))

end QINilpotent.PaperII.Neutral
