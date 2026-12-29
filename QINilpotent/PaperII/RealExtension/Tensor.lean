module

public import QINilpotent.PaperII.QuotientModel.Symmetry
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Analysis.Complex.Basic

/-! Complexification of the real target algebra by extension of scalars. The real embedding is faithful and the original generating space still generates. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {M : Type*} [LieRing M] [LieAlgebra ℝ M]

abbrev Complexified (M : Type*) [LieRing M] [LieAlgebra ℝ M] := ℂ ⊗[ℝ] M

noncomputable def realIn : M →ₗ⁅ℝ⁆ Complexified M where
  __ := TensorProduct.mk ℝ ℂ M 1
  map_lie' {x y} := by
    change (1:ℂ) ⊗ₜ[ℝ] ⁅x,y⁆ = ⁅(1:ℂ) ⊗ₜ[ℝ] x,(1:ℂ) ⊗ₜ[ℝ] y⁆
    rw [ExtendScalars.bracket_tmul,one_mul]

theorem realIn_injective : Function.Injective (realIn (M := M)) := by
  let f : ℂ →ₗ[ℝ] End ℝ M := Complex.reLm.smulRight LinearMap.id
  have t (x : M) : TensorProduct.lift f (realIn x) = x := by
    change TensorProduct.lift f ((1:ℂ) ⊗ₜ[ℝ] x) = x
    rw [TensorProduct.lift.tmul]
    exact one_smul ℝ _
  exact Function.LeftInverse.injective t

theorem complex_induction {p : Complexified M → Prop} (real : ∀ x : M, p (realIn x))
    (add : ∀ x y, p x → p y → p (x+y)) (scalar : ∀ t : ℂ, ∀ x, p x → p (t • x))
    (u : Complexified M) : p u := by
  induction u using TensorProduct.inductionOn with
  | tmul t x =>
    have e : t • realIn x = t ⊗ₜ[ℝ] x := by
      change t • ((1:ℂ) ⊗ₜ[ℝ] x) = _
      rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [← e]
    exact scalar _ _ (real x)
  | add x y a b => exact add x y a b

theorem generates {P : Set M} (h : LieSubalgebra.lieSpan ℝ M P = ⊤)
    {Q : Set (Complexified M)} (m : ∀ x ∈ P, realIn x ∈ Q) :
    LieSubalgebra.lieSpan ℂ (Complexified M) Q = ⊤ := by
  apply top_unique
  intro u _
  let N := LieSubalgebra.lieSpan ℂ (Complexified M) Q
  refine complex_induction (p := fun v => v ∈ N) ?_
    (fun _ _ => N.add_mem) (fun t _ => N.smul_mem t) u
  intro x
  have r : x ∈ LieSubalgebra.lieSpan ℝ M P := by rw [h]; trivial
  refine LieSubalgebra.lieSpan_induction ℝ (p := fun y _ => realIn y ∈ N)
    (fun y b => LieSubalgebra.subset_lieSpan (m y b)) ?_ ?_ ?_ ?_ r
  · rw [map_zero]; exact N.zero_mem
  · intro y z _ _ a b
    rw [map_add]; exact N.add_mem a b
  · intro a y _ b
    rw [map_smul,← algebraMap_smul ℂ a]
    exact N.smul_mem _ b
  intro y z _ _ a b
  rw [realIn.map_lie]
  exact N.lie_mem a b

end QINilpotent.PaperII.RealLayers
