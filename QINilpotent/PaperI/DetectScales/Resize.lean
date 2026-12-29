module

public import QINilpotent.PaperI.DetectScales.Least

/-! All side lengths dominate the least one. After dividing a chord of length R by its sides we stay in a fixed bounded set. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t R : ℝ} {a s : ℚ} {j : ι} {x : V}

theorem coord_stretch (r t : ℝ) (j : ι) (x : V) :
    f.e.coord j (stretch f r t x) = side r t (f.w j) * f.e.coord j x := by
  rw [← coord_piece f j (stretch f r t x),piece_stretch,map_smul,coord_piece,smul_eq_mul]

variable {f}

theorem LeastWeight.readout (h : LeastWeight f j) (ht : 0 < t) (R : ℝ) (x : V) :
    f.e.coord j (stretch f (chordRadius (f.w j) R t)⁻¹ t⁻¹ (clean f x)) =
      R⁻¹ * f.e.coord j x := by
  rw [coord_stretch,side_inv ht,chord_side ht,h.coord_clean]

theorem LeastWeight.contracts [Fintype ι] (h : LeastWeight f j) (ht : 1 ≤ t) (hR : 0 < R) :
    Contracts f (R • stretch f (chordRadius (f.w j) R t)⁻¹ t⁻¹) := by
  intro s hs
  have hp := zero_lt_one.trans_le ht
  have hr : 0 < chordRadius (f.w j) R t := by unfold chordRadius; positivity
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hs
  have le : R ≤ side (chordRadius (f.w j) R t) t (f.w k) :=
    (chord_side hp R (f.w j)).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub (Rat.cast_le.mpr (h.minimal k)) le_rfl)) hr.le)
  refine ⟨R * side (chordRadius (f.w j) R t)⁻¹ t⁻¹ (f.w k),?_,fun v hv => ?_⟩
  · rw [side_inv hp,← div_eq_mul_inv,abs_of_pos (div_pos hR (hR.trans_le le))]
    exact div_le_one_of_le₀ le (hR.le.trans le)
  · rw [LinearMap.smul_apply,stretch_layer f hv,smul_smul]

theorem LeastWeight.input [Fintype ι] [FiniteDimensional ℝ V]
    (h : LeastWeight f j) (ht : 1 ≤ t) (hR : 0 < R) (v : V) :
    ∃ w : V, ‖w‖ ≤ pieceBound f * ‖v‖ ∧
      stretch f (chordRadius (f.w j) R t) t w = R • v := by
  refine ⟨_,(h.contracts ht hR).norm v,?_⟩
  have hp := zero_lt_one.trans_le ht
  have hr : 0 < chordRadius (f.w j) R t := by unfold chordRadius; positivity
  rw [LinearMap.smul_apply,map_smul,stretch_cancel f hr hp]

end QINilpotent.PaperI.Geometry
