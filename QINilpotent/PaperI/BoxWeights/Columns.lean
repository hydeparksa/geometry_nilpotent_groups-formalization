module

public import QINilpotent.PaperI.BoxWeights.Common
public import QINilpotent.PaperI.BoxWeights.Levels

/-! A block diagonal interpolant obtained by keeping the matching weight in each column. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

noncomputable def interpolate (v : ι → V) : V →ₗ[ℝ] V :=
  f.e.constr ℝ fun j => piece f (f.w j) (v j)

theorem interpolate_eval (v : ι → V) (j : ι) :
    interpolate f v (f.e j) = piece f (f.w j) (v j) := by simp [interpolate]

theorem interpolate_block (v : ι → V) : IsBlock f (interpolate f v) := by
  apply IsBlock.of_basis
  intro j
  rw [interpolate_eval]
  exact piece_mem f _ _

noncomputable def blocks (A : V →ₗ[ℝ] V) := interpolate f (A ∘ f.e)

theorem blocks_apply (A : V →ₗ[ℝ] V) (hx : x ∈ f.layer s) :
    blocks f A x = piece f s (A x) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    rw [blocks,interpolate_eval,show f.w j = s from hj]
    rfl
  | zero => simp
  | add _ _ _ _ a b => rw [map_add,a,b,map_add,map_add]
  | smul a _ _ h => rw [map_smul,h,map_smul,map_smul]

theorem blocks_block (A : V →ₗ[ℝ] V) : IsBlock f (blocks f A) := interpolate_block f _

theorem interpolate_fixed {A : V →ₗ[ℝ] V} (ha : IsBlock f A) :
    interpolate f (A ∘ f.e) = A := by
  refine f.e.ext fun j => ?_
  rw [interpolate_eval,Function.comp_apply,piece_self f (ha _ _ (f.in_layer rfl))]

end QINilpotent.PaperI.Geometry
