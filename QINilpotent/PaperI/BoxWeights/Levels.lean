module

public import QINilpotent.PaperI.BoxWeights.Piece

/-! Finite expansion into weight spaces and the corresponding test for equality. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r s : ℚ} {x : V}
variable [Fintype ι]

noncomputable def levels : Finset ℚ := Finset.univ.image f.w

theorem mem_levels (j : ι) : f.w j ∈ levels f := Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem level_bounds (hs : s ∈ levels f) : s ∈ Icc (1/2 : ℚ) 1 := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hs
  exact f.bounds j

theorem sum_piece (x : V) : ∑ s ∈ levels f, piece f s x = x := by
  have he : ∑ s ∈ levels f, piece f s = LinearMap.id := by
    refine f.e.ext fun j => ?_
    simp only [LinearMap.sum_apply,piece_basis,LinearMap.id_apply]
    simp [mem_levels f j]
  rw [← LinearMap.sum_apply,he,LinearMap.id_apply]

theorem piece_ext {y : V} (h : ∀ s ∈ levels f, piece f s x = piece f s y) : x = y := by
  rw [← sum_piece f x,← sum_piece f y]
  exact Finset.sum_congr rfl h

omit [Fintype ι] in
theorem piece_stretch (a t : ℝ) (s : ℚ) (x : V) :
    piece f s (stretch f a t x) = side a t s • piece f s x := by
  have he : (piece f s).comp (stretch f a t) = side a t s • piece f s := by
    refine f.e.ext fun j => ?_
    rw [LinearMap.comp_apply,stretch_basis,map_smul,LinearMap.smul_apply,piece_basis]
    split
    · rw [‹f.w j = s›]
    · rw [smul_zero,smul_zero]
  exact LinearMap.congr_fun he x

end QINilpotent.PaperI.Geometry
