module

public import QINilpotent.PaperI.StableBracket.Hidden

/-! A fixed space with a saturated bracket image kills the action in the second argument. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {F : Submodule ℝ U → Submodule ℝ U} {β : U →ₗ[ℝ] U →ₗ[ℝ] W}

open Submodule
variable {H L : Type*} [LieRing H] [LieAlgebra ℝ H] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {N : LieIdeal ℝ H} (A : L →ₗ[ℝ] H) (V : Piece N (second N) U)
    (T : Piece (second N) (third N) W) {E : Submodule ℝ U}

theorem beta_action_zero (fixed : E ≤ fixedLayer A V)
    (sat : map₂ (beta V T) E ⊤ = map₂ (beta V T) E E) :
    map₂ (beta V T) E (actionRange A V) = ⊥ := by
  have act (X : L) (x : U) (hx : x ∈ E) : V.act A X x = 0 :=
    LinearMap.mem_ker.mp ((fixed.trans (iInf_le (fun a => LinearMap.ker (V.act A a)) X)) hx)
  have kill (X : L) : map₂ (beta V T) E E ≤ LinearMap.ker (T.act A X) := by
    refine map₂_le.mpr fun x hx y hy => LinearMap.mem_ker.mpr ?_
    rw [beta_action,act X x hx,act X y hy,map_zero,map_zero,LinearMap.zero_apply,zero_add]
  rw [actionRange,map₂_iSup_right]
  refine eq_bot_iff.mpr (iSup_le fun X => map₂_le.mpr fun x hx y hy => ?_)
  obtain ⟨z,rfl⟩ := hy
  have he := apply_mem_map₂ (beta V T) hx (show z ∈ (⊤ : Submodule ℝ U) from mem_top)
  rw [sat] at he
  have hh := LinearMap.mem_ker.mp (kill X he)
  rw [beta_action,act X x hx,map_zero,LinearMap.zero_apply,zero_add] at hh
  exact (Submodule.mem_bot ℝ).mpr hh

end QINilpotent.PaperI.Scaling
