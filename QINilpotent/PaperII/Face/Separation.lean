module

public import QINilpotent.PaperII.Face.Directions

/-! Every non-empty face of a finite polytope is exposed.
Collapse the directions parallel to the face, then separate its single
image point from the convex hull of all remaining letters. -/
@[expose] public section
namespace QINilpotent.PaperII.Face
open Module Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A P : Set E} {x y : E}

variable [FiniteDimensional ℝ E]

theorem supporting_form (f : A.Finite) (e : IsExtreme ℝ (convexHull ℝ A) P)
    (h : Convex ℝ P) (k : P.Nonempty) :
    ∃ (l : Dual ℝ E) (r : ℝ), (∀ x ∈ P, l x = r) ∧ ∀ x ∈ A, x ∉ P → l x < r := by
  obtain ⟨p,hp⟩ := k
  let S := directions h ⟨p,hp⟩
  let b := Module.finBasis ℝ (E ⧸ S)
  let q := b.equivFun.toLinearMap.comp S.mkQ
  have eq (x : E) : q x = q p ↔ ParallelTo P (x-p) := by
    rw [← sub_eq_zero,← map_sub]
    change b.equivFun (S.mkQ (x-p)) = 0 ↔ x-p ∈ S
    rw [map_eq_zero_iff b.equivFun b.equivFun.injective,Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
  have sub : convexHull ℝ (A \ P) ⊆ convexHull ℝ A \ P :=
    convexHull_min (fun _ m => ⟨subset_convexHull ℝ A m.1,m.2⟩)
      (e.convex_sdiff (convex_convexHull ℝ A))
  have n : q p ∉ convexHull ℝ (q '' (A \ P)) := by
    rw [← q.image_convexHull]
    rintro ⟨x,hx,g⟩
    exact (sub hx).2 (extreme_parallel h e (sub hx).1 hp ((eq x).mp g))
  have c := ((f.sdiff (t:=P)).image q).isCompact_convexHull ℝ
  obtain ⟨g,u,m,w⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) c.isClosed n
  refine ⟨g.toLinearMap.comp q,g (q p),?_,?_⟩
  · intro x hx
    exact congrArg g ((eq x).mpr ⟨x,p,1,hx,hp,one_pos,by simp⟩)
  · intro x hx a
    exact (m _ (subset_convexHull ℝ _ ⟨x,⟨hx,a⟩,rfl⟩)).trans w

end QINilpotent.PaperII.Face
