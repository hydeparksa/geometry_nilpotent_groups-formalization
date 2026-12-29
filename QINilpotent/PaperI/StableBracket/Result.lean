module

public import QINilpotent.PaperI.StableBracket.Equivariance

/-! The bracket identities, including vanishing on the invisible subspace. -/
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

structure StableBracket (F : Submodule ℝ U → Submodule ℝ U)
    (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (K : Submodule ℝ U) : Prop where
  invisible : map₂ β (stable F) (K ⊓ stable F) = ⊥
  top : map₂ β (stable F) ⊤ = map₂ β (stable F) (stable F)
  square : map₂ β (chain F 1) (chain F 1) = map₂ β (stable F) (stable F)
  second_top : map₂ β (chain F 2) ⊤ = map₂ β (stable F) (stable F)

theorem stable_bracket [FiniteDimensional ℝ U] {K : Submodule ℝ U} (h : Monotone F)
    (t : TwoLengths F (beta V T)) (fixed : F ⊤ ≤ fixedLayer A V)
    (hidden : F K ≤ actionRange A V) :
    StableBracket F (beta V T) K := by
  have he : stable F ≤ F ⊤ := by
    rw [← stable_fixed h]
    exact h le_top
  exact ⟨t.invisible h (beta_skew V T) hidden
    (beta_action_zero A V T (he.trans fixed) (t.stable_top h)),
    t.stable_top h,t.first_square h,t.second_top h⟩

end QINilpotent.PaperI.Scaling
