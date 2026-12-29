module

public import QINilpotent.PaperI.MarkMC.First
public import QINilpotent.PaperI.MarkedLift

/-! The coordinates on a subquotient of ideals, with an arbitrary linear section. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N J : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U]

structure Piece (N J : LieIdeal ℝ H) (U : Type*) [AddCommGroup U] [Module ℝ U] where
  le : J ≤ N
  p : H →ₗ[ℝ] U
  zero : ∀ x ∈ N, p x = 0 ↔ x ∈ J
  s : U →ₗ[ℝ] H
  mem : ∀ v, s v ∈ N
  inv : ∀ v, p (s v) = v

abbrev Factor (N J : LieIdeal ℝ H) :=
  N.toSubmodule ⧸ J.toSubmodule.comap N.toSubmodule.subtype

namespace Piece

theorem exists_piece (hle : J ≤ N) : Nonempty (Piece N J (Factor N J)) := by
  let V := J.toSubmodule.comap N.toSubmodule.subtype
  obtain ⟨p,hp⟩ := V.mkQ.exists_extend
  obtain ⟨s,hs⟩ := V.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  refine ⟨⟨hle,p,?_,N.toSubmodule.subtype.comp s,fun v => (s v).property,?_⟩⟩
  · intro x hx
    change (p.comp N.toSubmodule.subtype) ⟨x,hx⟩ = 0 ↔ _
    rw [hp]
    exact Submodule.Quotient.mk_eq_zero V
  · intro v
    change (p.comp N.toSubmodule.subtype) (s v) = v
    rw [hp]
    exact LinearMap.congr_fun hs v

noncomputable def standard (hle : J ≤ N) : Piece N J (Factor N J) :=
  (exists_piece hle).some

variable (P : Piece N J U)

theorem kill (x : H) (hx : x ∈ J) : P.p x = 0 := (P.zero x (P.le hx)).mpr hx

theorem diff (x : H) (hx : x ∈ N) : P.s (P.p x) - x ∈ J := by
  rw [← P.zero _ (N.sub_mem (P.mem _) hx),map_sub,P.inv,sub_self]

theorem descend {T : Type*} [AddCommGroup T] [Module ℝ T] (f : H →ₗ[ℝ] T)
    (hf : ∀ z ∈ J, f z = 0) (x : H) (hx : x ∈ N) : f (P.s (P.p x)) = f x := by
  simpa only [map_sub,sub_eq_zero] using hf _ (P.diff x hx)

end Piece

end QINilpotent.PaperI.Mark
