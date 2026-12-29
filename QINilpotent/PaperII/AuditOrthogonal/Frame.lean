module

public import QINilpotent.PaperII.WittFrame.Induction
public import QINilpotent.PaperII.OrthogonalLayers.Conclusion

/-! The complex orthogonal models in §13. Take all signs positive and
begin the Witt decomposition with an imaginary coefficient. This gives
both the simple operators and their weight coordinates in every dimension
at least three. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit.Orthogonal
open Module Matrix Set LieAlgebra
open Serre OrthogonalModel Witt PeriodicModel
open scoped RealInnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I : Type*} [DecidableEq I] [Fintype I] {t i : I}

noncomputable def standard (I : Type*) : Signs ℂ I := ⟨fun _ => 1,fun _ => one_mul _⟩

theorem operators (n : i ≠ t) (d : 3 ≤ Fintype.card I) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (p : Pattern J),
      Nonempty (System p (standard I) (plus t i Complex.I)
        (minus (standard I) t i Complex.I) ⊤) ∧ Nonempty (Roots p (weightAx t)) := by
  let S := (Finset.univ.erase t).erase i
  have g : Two (standard I) t i Complex.I := ⟨n.symm,by simp [standard]⟩
  have a : Tail (standard I) (plus t i Complex.I) (minus (standard I) t i Complex.I) t S := by
    refine ⟨g.plane,by simp [S],fun _ _ => rfl,?_⟩
    intro k b
    obtain ⟨c,f⟩ := Finset.mem_erase.mp b
    exact null_pair_orthogonal _ _ (Finset.mem_erase.mp f).1.symm c.symm
  obtain ⟨k,b,c⟩ := third n d
  obtain ⟨J,u,v,p,f,w,_⟩ := a.build ⟨k,by simp [S,Ne.symm c,Ne.symm b]⟩
  have z : insert t (insert i S) = Finset.univ := by
    rw [show insert i S = Finset.univ.erase t from Finset.insert_erase (by simp [n]),
      Finset.insert_erase (Finset.mem_univ _)]
  rw [g.replace S,z,space_univ] at f
  exact ⟨J,u,v,p,f,⟨w⟩⟩

end QINilpotent.PaperII.Audit.Orthogonal
