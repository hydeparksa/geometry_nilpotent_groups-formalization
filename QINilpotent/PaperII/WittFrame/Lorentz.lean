module

public import QINilpotent.PaperII.WittFrame.Induction

/-! In Lorentz coordinates the prescribed real null line is the first line of the complex system. The first pair uses the two real coordinate axes. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {I : Type*} [DecidableEq I] [Fintype I] {s : Signs ℝ I}
    {X Y : Matrix I I ℝ} {U V : Matrix I I ℂ} {a : I → ℝ} {b : I → ℂ}
attribute [local instance 100] LieRing.ofAssociativeRing
variable {i j t : I} {d : 3 ≤ Fintype.card I} {M : Type*} [LieRing M] [LieAlgebra ℝ M]
open RealLayers

omit [DecidableEq I] [Fintype I] in
theorem lorentz_pair (h : Lorentz s t) (n : i ≠ t) : Two s.complex t i 1 :=
  ⟨n.symm,by simp [Signs.complex,h.time,h.space _ n]⟩

omit [Fintype I] in
theorem cast_ray (t i : I) : (fun k => (ray t i 1 k : ℂ)) = plus t i 1 := by
  funext k
  simp [ray,plus,axis,Pi.single_apply]
  split_ifs <;> simp

theorem full_system (h : Lorentz s t) (n : i ≠ t) (d : 3 ≤ Fintype.card I) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (p : Pattern J),
      Nonempty (System p s.complex (fun k => (ray t i 1 k : ℂ)) (minus s.complex t i 1) ⊤) ∧
      Nonempty (Roots p (weightAx t)) := by
  let S := (Finset.univ.erase t).erase i
  have g : Two s.complex t i 1 := lorentz_pair h n
  have a : Tail s.complex (plus t i 1) (minus s.complex t i 1) t S := by
    refine ⟨g.plane,by simp [S],?_,?_⟩
    · intro k b
      have e := (Finset.mem_erase.mp (Finset.mem_erase.mp b).2).1
      simp [Signs.complex,h.space _ e]
    intro k b
    obtain ⟨c,f⟩ := Finset.mem_erase.mp b
    exact null_pair_orthogonal _ _ (Finset.mem_erase.mp f).1.symm c.symm
  obtain ⟨k,b,c⟩ := third n d
  obtain ⟨J,u,v,p,f,w,_⟩ := a.build ⟨k,by simp [S,Ne.symm c,Ne.symm b]⟩
  have z : insert t (insert i S) = Finset.univ := by
    rw [show insert i S = Finset.univ.erase t from Finset.insert_erase (by simp [n]),
      Finset.insert_erase (Finset.mem_univ _)]
  rw [g.replace S,z,space_univ] at f
  rw [cast_ray]
  exact ⟨J,u,v,p,f,⟨w⟩⟩

end QINilpotent.PaperII.Witt
