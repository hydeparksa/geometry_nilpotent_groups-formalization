module

public import QINilpotent.PaperI.ExampleContact.ResponseBounds

/-! Quantitative upper and lower bounds for the differential, uniform over the positive dilations used in the examples. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
open Paths
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}
variable {a : ℝ → Heis.H} {s : ℝ} {v : V}

noncomputable def B := D.response_bound.choose
noncomputable def time := min D.ε (1/(2*D.B))
noncomputable def factor (t : ℝ) := 1 + 2*D.B * |t|

theorem B_one : 1 ≤ D.B := D.response_bound.choose_spec.1
theorem B_pos : 0 < D.B := zero_lt_one.trans_le D.B_one
theorem time_pos : 0 < D.time := lt_min D.ε_pos (by have := D.B_pos; positivity)
theorem time_le : D.time ≤ D.ε := min_le_left _ _
theorem cost (ht : |t| ≤ D.time) : D.B * |t| ≤ 1/2 := by
  have hh := D.B_pos
  have h := (le_div_iff₀ (by positivity)).mp (ht.trans (min_le_right _ _))
  linarith

theorem factor_one (t : ℝ) : 1 ≤ D.factor t := by
  have := D.B_pos
  unfold factor
  exact le_add_of_nonneg_right (by positivity)

theorem bound (ht : |t| ≤ D.time) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (p : Plane) (v : V) :
    ‖D.response t z p v‖ ≤ D.B*‖v‖ :=
  (D.response t z p).le_of_opNorm_le
    (D.response_bound.choose_spec.2 _ (ht.trans D.time_le) _ hz _) _

theorem response_bi (ht : |t| ≤ D.time) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (p : Plane) (v : V) :
    let w := v + t • D.response t z p v
    ‖w‖ ≤ D.factor t * ‖v‖ ∧ ‖v‖ ≤ D.factor t * ‖w‖ := by
  intro w
  have r : ‖t • D.response t z p v‖ ≤ D.B * |t| * ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,mul_comm D.B,mul_assoc]
    exact mul_le_mul_of_nonneg_left (D.bound ht hz p v) (abs_nonneg _)
  have he : ‖v‖ ≤ ‖w‖ + D.B * |t| * ‖v‖ := by
    refine le_trans ?_ (add_le_add le_rfl r)
    simpa [w] using norm_sub_le w (t • D.response t z p v)
  have hl : ‖v‖ ≤ 2*‖w‖ := by
    linarith [mul_le_mul_of_nonneg_right (D.cost ht) (norm_nonneg v)]
  have hb : 0 ≤ D.B * |t| := mul_nonneg D.B_pos.le (abs_nonneg _)
  constructor
  · have u : ‖w‖ ≤ ‖v‖ + D.B * |t| * ‖v‖ := (norm_add_le _ _).trans (add_le_add le_rfl r)
    unfold factor
    linarith [mul_nonneg hb (norm_nonneg v)]
  unfold factor
  linarith [mul_le_mul_of_nonneg_left hl hb]

end Recipe

end QINilpotent.PaperI.Examples.Contact
