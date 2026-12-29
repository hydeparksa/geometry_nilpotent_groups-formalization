module

public import QINilpotent.PaperI.DetectScales.Resize

/-! Testing the ends of two nested chords against a single approximation cancels its linear part exactly. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    {r t R : ℝ} {a s : ℚ} {j : ι} {x : V}
variable {f} [Fintype ι] [FiniteDimensional ℝ V]

theorem LeastWeight.chord (h : LeastWeight f j) (ht : 1 ≤ t) (hR : 0 < R)
    (v : V) (g : V → V) (L : V →ₗ[ℝ] V) {b : ℝ}
    (est : ∀ w : V, ‖w‖ ≤ pieceBound f * ‖v‖ →
      ‖stretch f (chordRadius (f.w j) R t)⁻¹ t⁻¹
        (clean f (g (stretch f (chordRadius (f.w j) R t) t w))) - L w‖ ≤ b) :
    |2 * f.e.coord j (g ((R/2) • v)) - f.e.coord j (g (R • v))| ≤
      3 * ‖(f.e.coord j).toContinuousLinearMap‖ * b * R := by
  let l := (f.e.coord j).toContinuousLinearMap
  have bound (w : V) (hw : ‖w‖ ≤ pieceBound f * ‖v‖) :
      |R⁻¹ * f.e.coord j (g (stretch f (chordRadius (f.w j) R t) t w)) -
        f.e.coord j (L w)| ≤ ‖l‖ * b := by
    have hh := (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (est w hw) (norm_nonneg l))
    rw [Real.norm_eq_abs] at hh
    simpa only [l,LinearMap.coe_toContinuousLinearMap',map_sub,
      h.readout (zero_lt_one.trans_le ht)] using hh
  obtain ⟨w,hw,eq⟩ := h.input ht hR v
  have full := bound w hw
  have half := bound ((1/2:ℝ) • w) (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_nonneg w])
  rw [map_smul,eq,smul_smul,show (1/2:ℝ)*R = R/2 by ring,map_smul,map_smul,smul_eq_mul] at half
  rw [eq] at full
  change _ ≤ 3 * ‖l‖ * b * R
  rw [← div_le_iff₀ hR,← abs_of_pos hR,← abs_div,abs_of_pos hR,div_eq_inv_mul]
  rw [abs_le] at full half ⊢
  constructor <;> linarith

end QINilpotent.PaperI.Geometry
