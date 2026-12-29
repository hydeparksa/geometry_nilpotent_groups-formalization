module

public import QINilpotent.PaperII.WittFrame.Assemble

/-! Existence of the simple system and the weight coordinates by induction on the number of unused spatial directions. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℂ I}
    {a b u v w z x y : I → ℂ} {X Y : Matrix I I ℂ} {P Q : Submodule ℂ (I → ℂ)}
    {B : LieSubalgebra ℂ (Matrix I I ℂ)}
variable {i j k t : I} {S T : Finset I}

theorem Tail.build (h : Tail s a b t S) (m : S.Nonempty) : Built s a b t S := by
  induction S using Finset.strongInductionOn generalizing a b t with
  | _ S ih =>
    obtain ⟨i,p⟩ := m
    by_cases g : (S.erase i).Nonempty
    · obtain ⟨j,q⟩ := g
      have n := (Finset.mem_erase.mp q).1.symm
      have k := (Finset.mem_erase.mp q).2
      let T := (S.erase i).erase j
      have z : S = insert i (insert j T) := by
        rw [show insert j T = S.erase i from Finset.insert_erase q,Finset.insert_erase p]
      by_cases r : T.Nonempty
      · have d : T ⊂ S := (Finset.erase_ssubset q).trans (Finset.erase_ssubset p)
        have g := h.next p k n d.1
          (by simp [T]) (by simp [T])
        exact h.more p k n z (ih T d g r)
      rw [Finset.not_nonempty_iff_eq_empty.mp r] at z
      exact h.pair p k n z
    have e : S = {i} := by
      have f := Finset.insert_erase p
      rw [Finset.not_nonempty_iff_eq_empty.mp g] at f
      exact f.symm
    subst S
    exact h.one

end QINilpotent.PaperII.Witt
