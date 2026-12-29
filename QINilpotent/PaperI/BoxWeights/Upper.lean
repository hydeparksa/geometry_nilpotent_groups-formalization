module

public import QINilpotent.PaperI.BoxWeights.Columns

/-! Keeping the diagonal is multiplicative for maps preserving the upper flag. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}

def Upper (A : V →ₗ[ℝ] V) := ∀ s, ∀ x ∈ f.high s, A x ∈ f.high s

theorem layer_high (s : ℚ) : f.layer s ≤ f.high s := by
  apply Submodule.span_mono
  exact Set.image_mono fun i m => (show f.w i = s from m).ge

variable {f} {A B : V →ₗ[ℝ] V}

theorem Upper.on_layer (ha : Upper f A) (hx : x ∈ f.layer s) : A x ∈ f.high s :=
  ha s x (layer_high f s hx)

theorem Upper.project (ha : Upper f A) (hx : x ∈ f.high s) :
    piece f s (A (piece f s x)) = piece f s (A x) := by
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j,hj,rfl⟩ := h
    rcases (show s ≤ f.w j from hj).eq_or_lt with he|hl
    · rw [piece_basis,ite_eq_left he.symm]
    · rw [piece_basis,ite_eq_right hl.ne',map_zero,map_zero,
        piece_lower f (ha.on_layer (f.in_layer rfl)) hl]
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add,a,b]
  | smul a _ _ h => simp only [map_smul,h]

theorem Upper.comp_blocks (ha : Upper f A) (hb : Upper f B) :
    (blocks f A).comp (blocks f B) = blocks f (A.comp B) := by
  refine f.e.ext fun j => ?_
  have h := f.in_layer (i := j) rfl
  rw [LinearMap.comp_apply,blocks_apply _ _ ((blocks_block f B) _ _ h),
    blocks_apply _ B h,blocks_apply _ (A.comp B) h,LinearMap.comp_apply,ha.project (hb.on_layer h)]

end QINilpotent.PaperI.Geometry
