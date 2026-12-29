module

public import QINilpotent.PaperII.Variation.Leibniz
public import QINilpotent.Common.VectorFunctional

/-! Uniform estimates form a subspace of scalar families. To prove
one such estimate we can therefore apply an arbitrary algebraic
functional killing this subspace. This handles all fixed derivatives
of the contact errors at once. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Weak Cartan
open scoped ContDiff

variable {ι : Type*}

def controlled (w : ι → ℝ) : Submodule ℝ (ι → ℝ) where
  carrier := {u | ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖u j‖ ≤ C*w j}
  zero_mem' := ⟨0,le_rfl,fun _ => by simp⟩
  add_mem' := by
    rintro u v ⟨C,hC,h⟩ ⟨B,hB,b⟩
    refine ⟨C+B,add_nonneg hC hB,fun j => ?_⟩
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h j) (b j))
  smul_mem' := by
    rintro r u ⟨C,hC,h⟩
    refine ⟨‖r‖*C,by positivity,fun j => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)

theorem control_of_annihilators {w u : ι → ℝ}
    (h : ∀ F ∈ (controlled w).dualAnnihilator, F u = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖u j‖ ≤ C*w j := by
  change u ∈ controlled w
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := controlled w)]
  exact (Submodule.mem_dualCoannihilator u).mpr h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : (ι → ℝ) →ₗ[ℝ] ℝ} {w : ι → ℝ}

theorem kill_bound (hf : F ∈ (controlled w).dualAnnihilator) {u : ι → E}
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ j, ‖u j‖ ≤ C*w j) :
    vectorFunctional F u = 0 := by
  apply Forms.form_sep
  intro a
  rw [map_zero]
  change a.toLinearMap (vectorFunctional F u) = _
  rw [vectorFunctional_eval]
  apply (Submodule.mem_dualAnnihilator F).mp hf
  refine ⟨‖a‖*C,by positivity,fun j => ?_⟩
  rw [mul_assoc]
  exact (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _))

theorem kill_modulo (hf : F ∈ (controlled w).dualAnnihilator)
    {A : Submodule ℝ E} {u z : ι → E} (hz : ∀ j, z j ∈ A)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ j, ‖u j - z j‖ ≤ C*w j) :
    vectorFunctional F u ∈ A := by
  have eq := kill_bound hf (u := u - z) hc h
  rw [map_sub,sub_eq_zero] at eq
  let v : ι → A := fun j => ⟨z j,hz j⟩
  rw [eq,show vectorFunctional F z = A.subtype (vectorFunctional F v) from
    (vectorFunctional_map F v A.subtype).symm]
  exact (vectorFunctional F v).property

end QINilpotent.PaperII.Variation
