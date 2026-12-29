module

public import QINilpotent.PaperII.WittSystem.Step

/-! Euclidean coordinates for a classical chain. The first coordinate belongs to the root span, and each root has a prescribed coroot value there. -/
@[expose] public section
namespace QINilpotent.PaperII.Witt
open Module Set LieAlgebra
open Matrix Serre OrthogonalModel
open scoped RealInnerProductSpace

variable {J V : Type*} [DecidableEq J] {d : Pattern J}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e f g : V}

structure Roots (d : Pattern J) (e : V) where
  α : J → V
  unit : ‖e‖ = 1
  independent : LinearIndependent ℝ α
  span : e ∈ Submodule.span ℝ (range α)
  cartan : ∀ i j, 2 * ⟪α i,α j⟫ = ‖α i‖ ^ 2 * (d.A.entry i j : ℝ)
  first : ∀ i, ⟪α i,e⟫ = (d.first i : ℝ)
  label : ∀ i, 2 * ⟪α i,e⟫ = ‖α i‖ ^ 2 * (d.mark i : ℝ)

namespace Roots
variable (c : Roots d e)

def next (f : V) (i : Option J) := Option.elim i (f-e) c.α

theorem perpendicular (p : ∀ i, ⟪f,c.α i⟫ = 0)
    {x : V} (m : x ∈ Submodule.span ℝ (range c.α)) : ⟪f,x⟫ = 0 := by
  induction m using Submodule.span_induction with
  | mem y l =>
    obtain ⟨i,rfl⟩ := l
    exact p i
  | zero => rw [inner_zero_right]
  | add x y _ _ h g => rw [inner_add_right,h,g,add_zero]
  | smul a x _ h => rw [real_inner_smul_right,h,mul_zero]

theorem next_independent (u : ‖f‖ = 1) (p : ∀ i, ⟪f,c.α i⟫ = 0) :
    LinearIndependent ℝ (c.next f) := by
  apply linearIndependent_option.mpr
  refine ⟨c.independent,?_⟩
  change f-e ∉ Submodule.span ℝ (range c.α)
  intro h
  have t : f ∈ Submodule.span ℝ (range c.α) := by
    simpa only [sub_add_cancel] using Submodule.add_mem _ h c.span
  have z := c.perpendicular p t
  rw [real_inner_self_eq_norm_sq,u,one_pow] at z
  exact one_ne_zero z

theorem next_span (f : V) : f ∈ Submodule.span ℝ (range (c.next f)) := by
  have t : e ∈ Submodule.span ℝ (range (c.next f)) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨some i,rfl⟩) c.span
  have q : f-e ∈ Submodule.span ℝ (range (c.next f)) := Submodule.subset_span ⟨none,rfl⟩
  simpa only [sub_add_cancel] using Submodule.add_mem _ q t

end Roots

end QINilpotent.PaperII.Witt
