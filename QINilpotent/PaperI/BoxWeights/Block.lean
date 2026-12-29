module

public import QINilpotent.PaperI.BoxWeights.Piece

/-! Block diagonal maps are exactly the linear maps preserving all weight spaces. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

def IsBlock (A : V →ₗ[ℝ] V) := ∀ s, ∀ x ∈ f.layer s, A x ∈ f.layer s

variable {f} {A : V →ₗ[ℝ] V}

theorem IsBlock.of_basis (h : ∀ j, A (f.e j) ∈ f.layer (f.w j)) : IsBlock f A := by
  intro s
  change f.layer s ≤ (f.layer s).comap A
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  rw [← show f.w j = s from hj]
  exact h j

theorem IsBlock.piece_apply (h : IsBlock f A) (s : ℚ) (x : V) :
    piece f s (A x) = A (piece f s x) := by
  have he : (piece f s).comp A = A.comp (piece f s) := by
    refine f.e.ext fun j => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,piece_layer f s
      (h _ _ (f.in_layer (i := j) rfl)),piece_basis]
    split <;> simp
  exact LinearMap.congr_fun he x

theorem IsBlock.stretch_apply (h : IsBlock f A) (a t : ℝ) (x : V) :
    stretch f a t (A x) = A (stretch f a t x) := by
  have he : (stretch f a t).comp A = A.comp (stretch f a t) := by
    refine f.e.ext fun j => ?_
    rw [LinearMap.comp_apply,LinearMap.comp_apply,stretch_layer f
      (h _ _ (f.in_layer (i := j) rfl)),stretch_basis,map_smul]
  exact LinearMap.congr_fun he x

end QINilpotent.PaperI.Geometry
