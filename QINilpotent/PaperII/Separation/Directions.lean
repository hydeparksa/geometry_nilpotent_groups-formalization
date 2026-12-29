module

public import QINilpotent.PaperII.Moments.Rank

/-! A direction separates the parameter if some output projection
kills that column and still detects every parameter in the other
columns. The direct sum hypothesis gives a spanning set of such
directions. -/
@[expose] public section
namespace QINilpotent.PaperII.Separation
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open QINilpotent.PaperII.Moments

variable {V E Z : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E}
    {y : V} {A : E →ₗ[ℝ] E} {z : Z}

def Separates (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) (y : V) : Prop :=
  ∃ A : E →ₗ[ℝ] E, (∀ z, A (X z y) = 0) ∧ (∀ z, (∀ v, A (X z v) = 0) → z = 0)

def Spanning (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Prop :=
  Submodule.span ℝ {y | Separates X y} = ⊤

theorem trivial [Subsingleton Z] (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Spanning X := by
  apply top_unique
  intro y _
  exact Submodule.subset_span (show Separates X y from ⟨0,fun _ => rfl,
    fun _ _ => Subsingleton.elim _ _⟩)

structure Blocks (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) {ι : Type*}
    (P : ι → Submodule ℝ V) (Q : ι → Submodule ℝ E) : Prop where
  spans : (⨆ j, P j) = ⊤
  disjoint : Pairwise fun j k => Disjoint (Q j) (Q k)
  maps : ∀ j z v, v ∈ P j → X z v ∈ Q j
  detects : ∀ j z, (∀ v ∈ P j, X z v = 0) → z = 0

variable {ι : Type*} [Nontrivial ι] {P : ι → Submodule ℝ V} {Q : ι → Submodule ℝ E}

theorem Blocks.spanning (h : Blocks X P Q) : Spanning X := by
  apply top_unique
  rw [← h.spans]
  refine iSup_le fun j v m => Submodule.subset_span ?_
  obtain ⟨k,n⟩ := exists_ne j
  obtain ⟨S,t⟩ := (Q j).exists_isCompl
  refine ⟨S.projection (Q j) t.symm,fun z =>
    (Submodule.projection_apply_eq_zero_iff t.symm).mpr (h.maps j z v m),?_⟩
  intro z a
  exact h.detects k z fun u b => Submodule.disjoint_def.mp (h.disjoint n) _
    (h.maps k z u b) ((Submodule.projection_apply_eq_zero_iff t.symm).mp (a u))

theorem Blocks.injective (h : Blocks X P Q) : Function.Injective X := by
  intro a b d
  apply sub_eq_zero.mp
  apply h.detects (Classical.arbitrary ι)
  intro x _
  rw [map_sub,d,sub_self,LinearMap.zero_apply]

end QINilpotent.PaperII.Separation
