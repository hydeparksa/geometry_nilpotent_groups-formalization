module

public import QINilpotent.PaperII.Rows.Determinant

/-! Uniform bounds and measurability for a fixed choice of
the scalar rows, including at the exceptional points. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {a b χ : E → ℝ} {Y Z : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin d}
    {g : Fin d → E → ℝ} {ξ : E →L[ℝ] ℝ}
open Forms

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem LipRows.common (h : LipRows g) : ∃ k, ∀ i, LipschitzWith k (g i) := by
  choose K l using h
  exact ⟨∑ i, K i,fun i => (l i).weaken
    (Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ i))⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem LipRows.pack (h : LipRows g) :
    ∃ k, LipschitzWith k (fun x i => g i x) := by
  obtain ⟨k,hk⟩ := h.common
  exact ⟨k,LipschitzWith.of_dist_le_mul fun x y =>
    (dist_pi_le_iff (mul_nonneg k.coe_nonneg dist_nonneg)).mpr fun i => (hk i).dist_le_mul x y⟩

omit [FiniteDimensional ℝ E] in
theorem LipRows.det (h : LipRows g) (w : Fin d → E) :
    Bounded (fun x => (rowMatrix g w x).det) := by
  obtain ⟨k,hk⟩ := h.common
  simp_rw [← det_rows]
  constructor
  · apply (top d).toContinuousMultilinearMap.cont.measurable.comp
      (f := fun x => rows g x ∘ w)
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (derivative_bound (hk j) (w i)).meas
  refine ⟨‖top d‖ * ∏ i, (k:ℝ) * ‖w i‖,fun x => ?_⟩
  refine ((top d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) ?_) (norm_nonneg _))
  intro i _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg k.coe_nonneg (norm_nonneg _))).mpr fun j => ?_
  exact ((fderiv ℝ (g j) x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ (hk j)) (norm_nonneg _))

theorem LipRows.field (h : LipRows g) (v : Fin (d+1) → E) : Field (cof g v) := by
  choose K b using fun i : Fin (d+1) => (h.det (i.removeNth v)).bound
  constructor
  · exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.mul (h.det (i.removeNth v)).meas).smul measurable_const
  refine ⟨∑ i, ‖sign i‖ * K i * ‖v i‖, fun x => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,norm_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b i x) (norm_nonneg _)) (norm_nonneg _)

theorem LipRows.free (h : LipRows g) : Equation μ 1 g := by
  let f (x : E) (i : Fin d) := g i x
  have rank : ∀ᵐ x ∂μ, finrank ℝ (plane f x) ≤ d := by
    filter_upwards with x
    simpa [Box] using Submodule.finrank_le (plane f x)
  obtain ⟨k,hk⟩ := h.pack
  have w : Weight d (fun _ : Submodule ℝ (Box d) => 1) :=
    ⟨⟨1,by simp⟩,measurable_const⟩
  apply equation_of_weak (mult_leaf_one hk rank w (top d))
  filter_upwards [ae_all_iff.mpr fun i => (h i).choose_spec.ae_differentiableAt
    (μ := μ)] with x hx
  unfold weighted pull
  rw [fderiv_pi hx]
  rfl

end QINilpotent.PaperII.Leaf
