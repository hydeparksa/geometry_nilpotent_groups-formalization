module

public import QINilpotent.PaperI.BoxDiagonal.Stack

/-! Assembling the diagonal gives an automorphism before passing to the quotient by the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable (A : ℚ → V ≃ₗ[ℝ] V)

structure BlockIso (a : V ≃ₗ[ℝ] V) : Prop where
  block : IsBlock f a.toLinearMap
  inv : IsBlock f a.symm.toLinearMap
  common : ∀ x, a x ∈ τ.common ↔ x ∈ τ.common

theorem stack_iso (h : ∀ s, FlagIso f (A s)) :
    ∃ B : V ≃ₗ[ℝ] V, BlockIso f B ∧ B.toLinearMap = stack f A := by
  let L := stack f A
  let R := stack f (fun s => (A s).symm)
  have hl (x : V) : R (L x) = x := LinearMap.congr_fun (stack_identity h) x
  have hr (x : V) : L (R x) = x :=
    LinearMap.congr_fun (stack_identity (A := fun s => (A s).symm) (fun s => (h s).symm)) x
  let B : V ≃ₗ[ℝ] V := { L with invFun := R, left_inv := hl, right_inv := hr }
  refine ⟨B,⟨stack_block f A,stack_block f (fun s => (A s).symm),fun x => ?_⟩,rfl⟩
  refine ⟨fun hx => ?_,stack_common h⟩
  have ht : R (L x) ∈ τ.common :=
    stack_common (A := fun s => (A s).symm) (fun s => (h s).symm) hx
  rwa [hl] at ht

theorem flag_id : FlagIso f (LinearEquiv.refl ℝ V) :=
  ⟨fun _ _ h => h,fun _ _ h => h,fun _ => Iff.rfl⟩

end QINilpotent.PaperI.Geometry
