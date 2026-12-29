module

public import QINilpotent.PaperI.BoxDomain.Exists

/-! Products and inverses of the two-parameter changes of side lengths. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t a h : ℝ}

theorem side_mul (ht : 0 < t) (hh : 0 < h) (s : ℚ) :
    side r t s * side a h s = side (r*a) (t*h) s := by
  rw [side,side,side,Real.mul_rpow ht.le hh.le]
  ring

theorem side_inv (ht : 0 < t) (s : ℚ) :
    side r⁻¹ t⁻¹ s = (side r t s)⁻¹ := by
  rw [side,side,Real.inv_rpow ht.le,mul_inv]

theorem stretch_mul (r a : ℝ) (ht : 0 < t) (hh : 0 < h) :
    (stretch f r t).comp (stretch f a h) = stretch f (r*a) (t*h) := by
  refine f.e.ext fun j => ?_
  rw [LinearMap.comp_apply,stretch_basis,map_smul,stretch_basis,smul_smul,
    mul_comm,side_mul ht hh,stretch_basis]

theorem stretch_unit : stretch f 1 1 = LinearMap.id :=
  LinearMap.ext fun x => (stretch_one f x).trans (one_smul _ _)

theorem stretch_cancel (hr : 0 < r) (ht : 0 < t) (x : V) :
    stretch f r t (stretch f r⁻¹ t⁻¹ x) = x := by
  rw [← LinearMap.comp_apply,stretch_mul f _ _ ht (inv_pos.mpr ht),
    mul_inv_cancel₀ hr.ne',mul_inv_cancel₀ ht.ne',stretch_unit,LinearMap.id_apply]

theorem stretch_scalar (r t : ℝ) : stretch f r t = r • stretch f 1 t := by
  refine f.e.ext fun j => ?_
  rw [LinearMap.smul_apply,stretch_basis,stretch_basis,smul_smul,side,side,one_mul]

end QINilpotent.PaperI.Geometry
