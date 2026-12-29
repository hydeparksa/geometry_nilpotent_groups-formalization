module

public import QINilpotent.PaperI.NetRange.Base

/-! The diagonal change of horizontal lengths in the adapted frame. Only the interval of weights enters the upper bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t : ℝ}

noncomputable def side (r t : ℝ) (s : ℚ) := r * t ^ ((s:ℝ) - 1/2)

noncomputable def stretch (r t : ℝ) : V →ₗ[ℝ] V :=
  f.e.constr ℝ fun j => side r t (f.w j) • f.e j

theorem stretch_basis (j : ι) :
    stretch f r t (f.e j) = side r t (f.w j) • f.e j := by simp [stretch]

theorem stretch_layer {s : ℚ} {v : V} (hv : v ∈ f.layer s) :
    stretch f r t v = side r t s • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rw [stretch_basis,show f.w j = s from hj]
  | zero => rw [map_zero,smul_zero]
  | add _ _ _ _ h k => rw [map_add,h,k,smul_add]
  | smul a _ _ h => rw [map_smul,h,smul_comm (side r t s) a]

theorem stretch_one (v : V) : stretch f r 1 v = r • v := by
  have he : stretch f r 1 = r • LinearMap.id := by
    apply f.e.ext
    intro j
    rw [stretch_basis,side,Real.one_rpow,mul_one]
    rfl
  rw [he]
  rfl

theorem side_le (hr : 0 ≤ r) (ht : 1 ≤ t) (j : ι) :
    ‖side r t (f.w j)‖ ≤ r * t ^ (1 / 2 : ℝ) := by
  have hp := zero_le_one.trans ht
  have hu : (f.w j : ℝ) ≤ 1 := by exact_mod_cast (f.bounds j).2
  rw [side,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) hr

end QINilpotent.PaperI.Geometry
