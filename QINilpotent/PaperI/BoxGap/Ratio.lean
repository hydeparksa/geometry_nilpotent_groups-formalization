module

public import QINilpotent.PaperI.BoxGap.Gap

/-! Conjugating a linear map by the change of side lengths gives one power of the aspect ratio per matrix entry. -/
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
variable {d t : ℝ} {A : V →ₗ[ℝ] V}

noncomputable def conjugateBlock (t : ℝ) (A : V →ₗ[ℝ] V) :=
  (stretch f 1 t⁻¹).comp (A.comp (stretch f 1 t))

omit [Fintype ι]

theorem side_ratio (ht : 0 < t) (r s : ℚ) : side 1 t r * side 1 t⁻¹ s = t^((r:ℝ)-(s:ℝ)) := by
  rw [side,side,one_mul,one_mul,Real.inv_rpow ht.le,← div_eq_mul_inv,← Real.rpow_sub ht]
  congr 1
  ring

theorem conjugate_piece (A : V →ₗ[ℝ] V) (ht : 0 < t) (hx : x ∈ f.layer r) (s : ℚ) :
    piece f s (conjugateBlock f t A x) = t^((r:ℝ)-(s:ℝ)) • piece f s (A x) := by
  rw [conjugateBlock,LinearMap.comp_apply,LinearMap.comp_apply,stretch_layer f hx,
    map_smul,map_smul,map_smul,piece_stretch,smul_smul,side_ratio ht]

theorem conjugate_diag (A : V →ₗ[ℝ] V) (ht : 0 < t) (hx : x ∈ f.layer r) :
    piece f r (conjugateBlock f t A x - blocks f A x) = 0 := by
  rw [map_sub,conjugate_piece f A ht hx,sub_self,Real.rpow_zero,one_smul,
    blocks_apply f A hx,piece_self f (piece_mem f _ _),sub_self]

theorem conjugate_below (ha : Upper f A) (ht : 0 < t) (hx : x ∈ f.layer r) (hs : s < r) :
    piece f s (conjugateBlock f t A x - blocks f A x) = 0 := by
  rw [map_sub,conjugate_piece f A ht hx,piece_lower f (ha.on_layer hx) hs,smul_zero,
    piece_layer f s (blocks_block f A _ _ hx),ite_eq_right hs.ne',sub_zero]

end QINilpotent.PaperI.Geometry
