module

public import QINilpotent.PaperI.DetectScales.Chord

/-! A chord of weight s is long enough to read every row of weight at most s, modulo the common kernel. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)

noncomputable def row (j : ι) : Dual ℝ V := (f.e.coord j).comp (clean f)

theorem row_zero (j : ι) {x : V} (hx : x ∈ τ.common) : row f j x = 0 := by
  rw [row,LinearMap.comp_apply,clean_zero f hx,map_zero]

theorem chord_sub {R a b u z E : ℝ} (hR : 0 < R) (hu : |u| ≤ R)
    (h : |R⁻¹ * a - z| ≤ E) (g : |R⁻¹ * b - u/R * z| ≤ E) :
    |b - u/R * a| ≤ 2 * E * R := by
  have ha : |u/R| ≤ 1 := by rw [abs_div,abs_of_pos hR]; exact div_le_one_of_le₀ hu hR.le
  have h₁ : |u/R * (R⁻¹ * a - z)| ≤ E := by
    rw [abs_mul]
    exact (mul_le_mul ha h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [← div_le_iff₀ hR,← abs_of_pos hR,← abs_div,abs_of_pos hR,div_eq_inv_mul]
  rw [show R⁻¹ * (b - u/R * a) = (R⁻¹ * b - u/R*z) - u/R * (R⁻¹*a-z) by ring]
  exact (abs_sub _ _).trans ((add_le_add g h₁).trans_eq (two_mul _).symm)

theorem smul_short {r : ℝ} (hr : |r| ≤ 1) (v : V) : ‖r • v‖ ≤ ‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg v) hr

theorem chord_input {j : ι} {v : V} {s : ℚ} (hv : v ∈ f.layer s) (hw : f.w j ≤ s)
    {t R : ℝ} (ht : 1 ≤ t) (hR : 0 < R) :
    ∃ w : V, ‖w‖ ≤ ‖v‖ ∧ stretch f (chordRadius (f.w j) R t) t w = R • v := by
  let r := chordRadius (f.w j) R t
  have hp := zero_lt_one.trans_le ht
  have hr : 0 < r := by unfold r chordRadius; positivity
  have le : R ≤ side r t s :=
    (chord_side hp R (f.w j)).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (sub_le_sub (Rat.cast_le.mpr hw) le_rfl)) hr.le)
  have pd := hR.trans_le le
  refine ⟨(R / side r t s) • v,smul_short ?_ v,?_⟩
  · rw [abs_of_pos (div_pos hR pd)]
    exact div_le_one_of_le₀ le pd.le
  · change stretch f r t _ = _
    rw [map_smul,stretch_layer f hv,smul_smul,div_mul_cancel₀ _ pd.ne']

variable [FiniteDimensional ℝ V]

theorem chord {j : ι} {v : V} {s : ℚ} (hv : v ∈ f.layer s) (hw : f.w j ≤ s)
    {t R : ℝ} (ht : 1 ≤ t) (hR : 0 < R)
    (g : V → V) (L : V →ₗ[ℝ] V) {b : ℝ}
    (est : ∀ w : V, ‖w‖ ≤ ‖v‖ →
      ‖stretch f (chordRadius (f.w j) R t)⁻¹ t⁻¹
        (clean f (g (stretch f (chordRadius (f.w j) R t) t w))) - L w‖ ≤ b)
    {u : ℝ} (hu : |u| ≤ R) :
    |row f j (g (u • v)) - u/R * row f j (g (R • v))| ≤
      2 * ‖(f.e.coord j).toContinuousLinearMap‖ * b * R := by
  let l := (f.e.coord j).toContinuousLinearMap
  have hp := zero_lt_one.trans_le ht
  have bound (w : V) (hw' : ‖w‖ ≤ ‖v‖) :
      |R⁻¹ * row f j (g (stretch f (chordRadius (f.w j) R t) t w)) -
        f.e.coord j (L w)| ≤ ‖l‖ * b := by
    have hh := (l.le_opNorm _).trans (mul_le_mul_of_nonneg_left (est w hw') (norm_nonneg l))
    rw [Real.norm_eq_abs] at hh
    simpa only [l,LinearMap.coe_toContinuousLinearMap',map_sub,coord_stretch,side_inv hp,
      chord_side hp,row,LinearMap.comp_apply] using hh
  obtain ⟨w,hw',eq⟩ := chord_input f hv hw ht hR
  have full := bound w hw'
  have ha : |u/R| ≤ 1 := by rw [abs_div,abs_of_pos hR]; exact div_le_one_of_le₀ hu hR.le
  have part := bound ((u/R) • w) ((smul_short ha w).trans hw')
  rw [map_smul,eq,smul_smul,div_mul_cancel₀ _ hR.ne',map_smul,map_smul,smul_eq_mul] at part
  rw [eq] at full
  rw [mul_assoc 2 ‖_‖]
  exact chord_sub hR hu full part

end QINilpotent.PaperI.Moving
