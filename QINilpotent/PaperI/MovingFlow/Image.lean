module

public import QINilpotent.PaperI.MovingFlow.Leibniz

/-! A unipotent operator lifts to an automorphism precisely when its logarithm lifts to a derivation. No surjectivity of the observation map is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving.Newton
open Module Set
open Algebra Polynomial

open PaperII.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Module.End ℝ E} {m : ℕ}

variable (β : E →L[ℝ] E →L[ℝ] E)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : E →ₗ[ℝ] V) {U : Module.End ℝ V}

def liftable (U : Module.End ℝ V) : Prop :=
  ∃ A : E ≃ₗ[ℝ] E, (∀ x y, A (β x y) = β (A x) (A y)) ∧ ∀ x, p (A x) = p x + U (p x)

noncomputable def derivImage : Submodule ℝ (Module.End ℝ V) where
  carrier := {L | ∃ D : Module.End ℝ E, Leibniz β D ∧ ∀ x, p (D x) = L (p x)}
  zero_mem' := ⟨0,fun x y => by simp,fun x => by simp⟩
  add_mem' := by
    rintro L L' ⟨D,h,e⟩ ⟨D',h',e'⟩
    refine ⟨D+D',fun x y => ?_,fun x => ?_⟩
    · simp only [LinearMap.add_apply,map_add,h x y,h' x y]
      exact add_add_add_comm _ _ _ _
    · rw [LinearMap.add_apply,map_add,e,e',LinearMap.add_apply]
  smul_mem' := by
    rintro t L ⟨D,h,e⟩
    refine ⟨t • D,fun x y => ?_,fun x => ?_⟩
    · simp only [LinearMap.smul_apply,map_smul,h x y,smul_add]
      rfl
    · rw [LinearMap.smul_apply,map_smul,e,LinearMap.smul_apply]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem log_lifts (hu : U^m = 0) : liftable β p U ↔ logarithm U m ∈ derivImage β p := by
  constructor
  · rintro ⟨A,h,e⟩
    obtain ⟨N,⟨n,hn⟩,law,mark⟩ := Jordan.unipotent_lift (bilinear β) p
      (show IsNilpotent U from ⟨m,hu⟩) A.toLinearMap A.injective (fun x y => (h x y).symm) e
    refine ⟨logarithm N (max n m),
      log_leibniz β (pow_eq_zero_of_le (le_max_left n m) hn) law,fun x => ?_⟩
    rw [log_map p mark,log_later U hu (le_max_right n m)]
  · rintro ⟨D,h,e⟩
    refine ⟨timeOne D,timeOne_law β h,fun x => ?_⟩
    let A := LinearMap.toContinuousLinearMap D
    let L := LinearMap.toContinuousLinearMap (logarithm U m)
    have d (t : ℝ) : HasDerivAt (fun s => p (flow A s x)) (L (p (flow A t x))) t := by
      change HasDerivAt _ (logarithm U m (p _)) _
      rw [← e]
      exact p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (flow_vector A t x)
    have he := flow_solution L _ d 1
    rw [flow_zero,ContinuousLinearMap.id_apply] at he
    exact he.symm.trans (flow_logarithm hu _)

end QINilpotent.PaperI.Moving.Newton
