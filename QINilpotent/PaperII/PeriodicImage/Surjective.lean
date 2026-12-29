module

public import QINilpotent.PaperII.PeriodicImage.Image

/-! The matrix brackets generate every required layer, with all degrees retained in the preimages. -/
@[expose] public section
namespace QINilpotent.PaperII.PeriodicModel
open Module Set LieAlgebra
open Serre

variable {K ι L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [DecidableEq ι]
    {A : Datum ι} {s : Chevalley K A L} {D : Pair K L} {o : ι} {i j : Node o}
    {d : ι → ℤ} {u v : Positive K A} {x y z a b : L} {n m : ℤ}
namespace Model
variable (h : Model D s o) (f : Evaluation s)
include h

omit h in
theorem has_extra : s.X o ∈ (layer K A o 1).map f.map.toLinearMap :=
  ⟨_,layer_extra _ _ _,f.letter o⟩

omit h in
theorem map_bracket (a : x ∈ (layer K A o n).map f.map.toLinearMap)
    (b : y ∈ (layer K A o m).map f.map.toLinearMap) :
    ⁅x,y⁆ ∈ (layer K A o (n+m)).map f.map.toLinearMap := by
  obtain ⟨u,p,rfl⟩ := a
  obtain ⟨v,q,rfl⟩ := b
  exact ⟨_,layer_lie p q,f.map.map_lie _ _⟩

variable [Fintype ι]

theorem fill_odd (p : 0 < n) (k : ¬ Even n)
    (b : (layer K A o n).map f.map.toLinearMap ≠ ⊥) :
    D.P ≤ (layer K A o n).map f.map.toLinearMap := by
  refine D.simple _ ?_ (fun _ m => h.stable f p m) b
  rintro _ ⟨u,hu,rfl⟩
  have t := h.image f hu
  rwa [Pair.part,ite_eq_right k] at t

theorem first_onto : D.P ≤ (layer K A o 1).map f.map.toLinearMap :=
  h.fill_odd f (by decide) (by simp) ((Submodule.ne_bot_iff _).mpr
    ⟨s.X o,has_extra (o := o) f,(s.triple o (f.regular _)).e_ne_zero⟩)

theorem onto [CharZero K] {n : ℤ} (p : 0 < n) :
    D.part n ≤ (layer K A o n).map f.map.toLinearMap := by
  by_cases z : n = 1
  · rw [z,D.part_one]
    exact h.first_onto f
  have t := onto (n := n-1) (by omega)
  have e : Even (n-1) ↔ ¬Even n := by simp
  by_cases q : Even n
  · rw [Pair.part,ite_eq_left q]
    rw [Pair.part,ite_eq_right (by simp [e,q])] at t
    apply h.brackets
    intro x hx y hy
    have m := map_bracket f (h.first_onto f hx) (t hy)
    rwa [show 1 + (n-1) = n by omega] at m
  rw [Pair.part,ite_eq_right q]
  rw [Pair.part,ite_eq_left (e.mpr q)] at t
  apply h.fill_odd f p q
  obtain ⟨i,u⟩ := h.marked
  have m := map_bracket f (t (h.toral i)) (has_extra (o := o) f)
  rw [sub_add_cancel,s.hx,Datum.entry,ite_eq_right i.property] at m
  exact (Submodule.ne_bot_iff _).mpr ⟨_,m,smul_ne_zero (by simp [u])
    (s.triple o (f.regular _)).e_ne_zero⟩
termination_by n.toNat
decreasing_by omega

theorem lift_part [CharZero K] (p : 0 < n) (m : x ∈ D.part n) :
    ∃ u ∈ layer K A o n, f.map u = x := h.onto f p m

end Model

end QINilpotent.PaperII.PeriodicModel
