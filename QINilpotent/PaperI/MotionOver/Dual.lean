module

public import QINilpotent.PaperI.MotionOver.Annihilate
public import Mathlib.Algebra.Module.Submodule.Bilinear

/-! The scalar transport assertions give the inclusion of bracket subspaces by duality. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}

open Submodule

def TwoLengths (F : Submodule ℝ U → Submodule ℝ U) (β : U →ₗ[ℝ] U →ₗ[ℝ] W) :=
  ∀ ⦃A A'⦄, A ≤ A' → map₂ β (F A) A' ⊔ map₂ β A (F A') ≤ map₂ β (F A) (A ⊔ F A')

theorem twoLengths_of_rows
    (test : ∀ (l : Dual ℝ W) (A A' : Submodule ℝ U), A ≤ A' →
      (∀ i ∈ F A, ∀ j ∈ A ⊔ F A', l (β i j) = 0) →
      (∀ i ∈ F A, ∀ j ∈ A', l (β i j) = 0) ∧ (∀ i ∈ A, ∀ j ∈ F A', l (β i j) = 0)) :
    TwoLengths F β := by
  intro A A' h
  let Z := map₂ β (F A) (A ⊔ F A')
  change _ ≤ Z
  have ez : Z.dualAnnihilator.dualCoannihilator = Z := Subspace.dualAnnihilator_dualCoannihilator_eq
  rw [← ez]
  intro z hz
  apply (mem_dualCoannihilator _).mpr
  intro l hl
  have hh := test l A A' h (fun _ hi _ hj =>
    (mem_dualAnnihilator l).mp hl _ (apply_mem_map₂ β hi hj))
  exact (show map₂ β (F A) A' ⊔ map₂ β A (F A') ≤ LinearMap.ker l from
    sup_le (map₂_le.mpr hh.1) (map₂_le.mpr hh.2)) hz

end QINilpotent.PaperI.Scaling
