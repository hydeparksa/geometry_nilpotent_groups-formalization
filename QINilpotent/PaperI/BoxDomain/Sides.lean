module

public import QINilpotent.PaperI.BoxDomain.Compare

/-! The relative sides for a decrease of the aspect ratio lie between the half power and the full change of ordinary scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t a h : ℝ} [Fintype ι]

theorem side_range (ha : 0 < a) (hh : 0 < h) (le : h ≤ 1) {s : ℚ} (hs : s ∈ levels f) :
    a * h^(1/2 : ℝ) ≤ side a h s ∧ side a h s ≤ a := by
  have u : (s:ℝ) ≤ 1 := by exact_mod_cast (level_bounds f hs).2
  have l : (1:ℝ)/2 ≤ s := by simpa using (Rat.cast_le (K := ℝ)).mpr (level_bounds f hs).1
  rw [side]
  refine ⟨mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh le (by linarith)) ha.le,?_⟩
  exact mul_le_of_le_one_right ha.le (Real.rpow_le_one hh.le le (by linarith))

theorem stretch_small [FiniteDimensional ℝ V] (ha : 0 < a) (hh : 0 < h) (le : h ≤ 1) (x : V) :
    ‖stretch f a h x‖ ≤ pieceBound f * a * ‖x‖ := by
  refine by_pieces f _ ha.le ?_ x
  intro s hs y hy
  have b := side_range f ha hh le hs
  rw [stretch_layer f hy,norm_smul,Real.norm_of_nonneg ((show 0 ≤ a * h^(1/2 : ℝ) by positivity).trans b.1)]
  exact mul_le_mul_of_nonneg_right b.2 (norm_nonneg _)

theorem stretch_contracts (ha : 0 < a) (hh : 0 < h) (le : h ≤ 1)
    (hl : 1 ≤ a * h^(1/2 : ℝ)) : Contracts f (stretch f a⁻¹ h⁻¹) := by
  intro s hs
  have b := hl.trans (side_range f ha hh le hs).1
  refine ⟨side a⁻¹ h⁻¹ s,?_,fun _ y => stretch_layer f y⟩
  rw [side_inv hh,abs_inv,abs_of_nonneg (zero_le_one.trans b)]
  exact inv_le_one_of_one_le₀ b

end QINilpotent.PaperI.Geometry
