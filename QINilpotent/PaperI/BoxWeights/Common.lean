module

public import QINilpotent.PaperI.BoxWeights.Block

/-! Represent the quotient by the common kernel in a fixed weight-preserving complement. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

theorem complement_exists :
    ∃ P : V →ₗ[ℝ] V, IsBlock f P ∧ (∀ x, x - P x ∈ τ.common) ∧
      ∀ x ∈ τ.common, P x = 0 := by
  obtain ⟨u,hu⟩ := τ.common.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr τ.common.subtype_injective)
  let c := τ.common.subtype.comp (u.comp (piece f 1))
  have hc (x : V) : c x ∈ τ.common := (u _).property
  refine ⟨LinearMap.id - c,?_,fun x => ?_,fun x hx => ?_⟩
  · intro s x hx
    refine (f.layer s).sub_mem hx ?_
    by_cases h : s = 1
    · rw [h]
      exact f.first_le (τ.common_le_first (hc _))
    · have h' : c x = 0 := by simp [c,piece_layer f 1 hx,h]
      rw [h']
      exact Submodule.zero_mem _
  · rw [LinearMap.sub_apply,LinearMap.id_apply,sub_sub_cancel]
    exact hc x
  · rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]
    have m := f.first_le (τ.common_le_first hx)
    simp only [c,LinearMap.comp_apply,piece_self f m]
    exact congrArg τ.common.subtype (LinearMap.congr_fun hu (⟨x,hx⟩ : τ.common)).symm

noncomputable def clean : V →ₗ[ℝ] V := (complement_exists f).choose

theorem clean_block : IsBlock f (clean f) := (complement_exists f).choose_spec.1

theorem clean_diff (x : V) : x - clean f x ∈ τ.common :=
  (complement_exists f).choose_spec.2.1 x

theorem clean_zero (h : x ∈ τ.common) : clean f x = 0 :=
  (complement_exists f).choose_spec.2.2 x h

theorem clean_idem (x : V) : clean f (clean f x) = clean f x := by
  have eq := clean_zero f (clean_diff f x)
  rw [map_sub,sub_eq_zero] at eq
  exact eq.symm

end QINilpotent.PaperI.Geometry
