module

public import QINilpotent.PaperI.InnerIdeal.Inner

/-! The inner first marking is surjective, intertwines the outer action and kills inner brackets. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {A : L →ₗ[ℝ] H} {U : Type*} [AddCommGroup U] [Module ℝ U]

namespace FirstMap
variable (h : FirstMap e A N) (V : Piece N (second N) U)

noncomputable def marking (A : L →ₗ[ℝ] H) (V : Piece N (second N) U) :
    inner A N →ₗ[ℝ] U := (V.p.comp A).comp (inner A N).subtype

theorem action_zero {a : L} (ha : a ∈ inner A N) (v : U) : V.act A a v = 0 :=
  V.kill _ (LieSubmodule.lie_mem_lie (show A a ∈ N from ha) (V.mem v))

include h

theorem marking_onto [LieModule.IsNilpotent H H] : Function.Surjective (marking A V) := by
  intro v
  obtain ⟨a,ha⟩ := h.onto (V.s v)
  have he := N.sub_mem (V.mem v) (second_le N ha)
  rw [sub_sub_cancel] at he
  refine ⟨⟨a,he⟩,?_⟩
  have hh := V.kill _ ha
  rw [map_sub,V.inv,sub_eq_zero] at hh
  exact hh.symm

theorem intertwine (a : L) {b : L} (hb : b ∈ inner A N) :
    V.p (A (e.ad a b)) = V.act A a (V.p (A b)) := by
  rw [V.act_proj A _ _ hb]
  exact sub_eq_zero.mp ((map_sub V.p _ _).symm.trans (V.kill _ (h.curv _ _)))

theorem kill {a b : L} (ha : a ∈ inner A N) (hb : b ∈ inner A N) :
    V.p (A (e.ad a b)) = 0 := by rw [h.intertwine V a hb,action_zero V ha]

def over (A : L →ₗ[ℝ] H) (V : Piece N (second N) U) (B : Submodule ℝ U) :=
  inner A N ⊓ B.comap (V.p.comp A)

theorem over_closed (B : Submodule ℝ U) : e.closedUnder (over A V B) := by
  intro a ha b hb
  refine ⟨h.ideal a hb.1,?_⟩
  change V.p (A (e.ad a b)) ∈ B
  rw [h.kill V ha.1 hb.1]
  exact B.zero_mem

end FirstMap

end QINilpotent.PaperI.Mark
