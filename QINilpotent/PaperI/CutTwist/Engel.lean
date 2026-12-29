module

public import QINilpotent.PaperI.CutTwist.Generator

/-! On the space of rows use the contragredient Lie action. Engel supplies the next row over any proper subspace. -/
@[expose] public section
namespace QINilpotent.PaperI.Cuts
open Module Set
open Filter Topology PaperII.Weak
open scoped RealInnerProductSpace ContDiff

variable {G L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [AddCommGroup V] [Module ℝ V]

structure Rows (e : ExpChart G L) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  s : L →ₗ[ℝ] Module.End ℝ V
  lie : ∀ a b v, s a (s b v) = s (e.ad a b) v + s b (s a v)
  nil : ∀ a, IsNilpotent (s a)

namespace Rows

variable (s : Rows e V)

theorem next [FiniteDimensional ℝ L] (law : smoothLaw e)
    (W : Submodule ℝ V) (hw : W ≠ ⊤) : ∃ v, v ∉ W ∧ ∀ a, s.s a v ∈ W := by
  let _ := ExpChart.lieRing law
  let _ := ExpChart.lieAlgebra law
  let _ : LieRingModule L V := {
    bracket := fun a v => s.s a v
    add_lie := fun a b v => by
      rw [map_add,LinearMap.add_apply]
    lie_add := fun a v w => map_add (s.s a) v w
    leibniz_lie := s.lie }
  let _ : LieModule ℝ L V := {
    smul_lie := fun t a v => by
      change s.s (t • a) v = t • s.s a v
      rw [map_smul,LinearMap.smul_apply]
    lie_smul := fun t a v => map_smul (s.s a) t v }
  have hn : LieModule.IsNilpotent L V :=
    (LieModule.isNilpotent_iff_forall (R := ℝ)).mpr s.nil
  obtain ⟨k,hk⟩ := LieModule.IsNilpotent.nilpotent ℝ L V
  by_contra! no
  have hh (n : ℕ) : ∃ v ∈ LieModule.lowerCentralSeries ℝ L V n, v ∉ W := by
    induction n with
    | zero =>
      rw [LieModule.lowerCentralSeries_zero]
      by_contra! he
      exact hw (eq_top_iff.mpr fun x _ => he x (by trivial))
    | succ n ih =>
      obtain ⟨v,hv,hnv⟩ := ih
      obtain ⟨a,ha⟩ := no v hnv
      rw [LieModule.lowerCentralSeries_succ]
      exact ⟨s.s a v, LieSubmodule.lie_mem_lie
        (show a ∈ (⊤ : LieIdeal ℝ L) by trivial) hv,ha⟩
  have he := hh k
  rw [hk] at he
  simp at he

end Rows

end QINilpotent.PaperI.Cuts
