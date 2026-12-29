module

public import QINilpotent.PaperI.EstimateTests.Size

/-! Derivative bounds for the polynomial coefficients and the invariant
fields. A fixed field costs one derivative on every compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {b m : ℕ} {A B : ℝ} {K : Set L} {φ : Kernel e}

/-- Numerical estimate in the product rule. -/
theorem leibniz_bound {j : ℕ} (hj : j ≤ b) {f g : ℕ → ℝ}
    (hf : ∀ i ≤ j, 0 ≤ f i ∧ f i ≤ A) (hg : ∀ i ≤ j, 0 ≤ g i ∧ g i ≤ B) :
    (∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * f i * g (j-i)) ≤ 2^b * A * B := by
  have ha := (hf _ le_rfl).1.trans (hf _ le_rfl).2
  have hb := (hg _ le_rfl).1.trans (hg _ le_rfl).2
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A * B := by
      apply Finset.sum_le_sum
      intro i hi
      have le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hd := hg (j-i) (Nat.sub_le _ _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i le).2 (by positivity)) hd.2 hd.1
        (by positivity)
    _ = 2^j * A * B := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) ha) hb

theorem Supported.times {p : L → ℝ} (h : Supported K φ) (hp : ContDiff ℝ ∞ p) :
    Supported K (timesTest hp φ) :=
  (timesTest_support hp φ).trans (inter_subset_right.trans h)

theorem times_size {p : L → ℝ} (hp : ContDiff ℝ ∞ p) (hK : IsCompact K) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {φ : Kernel e}, Supported K φ → SmallTest b A φ →
      SmallTest b (C*A) (timesTest hp φ) := by
  obtain ⟨B,hB,k⟩ := compact_jets hp hK b
  refine ⟨2^b*B,by positivity,fun {A φ} hs ha => ?_⟩
  apply SmallTest.of_support (hs.times hp) (mul_nonneg (by positivity) ha.nonneg)
  intro j hj x hx
  rw [funext (timesTest_value hp φ)]
  apply (norm_iteratedFDeriv_mul_le hp (value_smooth φ) x (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  exact leibniz_bound hj (f := fun i => ‖iteratedFDeriv ℝ i p x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i (value φ) x‖)
    (fun i hi => ⟨norm_nonneg _,k i (hi.trans hj) x hx⟩)
    (fun i hi => ⟨norm_nonneg _,ha i (hi.trans hj) x⟩)

variable [IsTopologicalGroup G] (law : smoothLaw e)

theorem field_chart (v : L) (φ : Kernel e) :
    value (testField law univ v φ) = fun x => fderiv ℝ (value φ) x (leftDeriv e v id x) := by
  funext x
  rw [← left_value,left_chain law (value_smooth φ)]

theorem Supported.field (h : Supported K φ) (v : L) :
    Supported K (testField law univ v φ) := by
  apply Subset.trans _ h
  rw [field_chart]
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have notin : x ∉ tsupport (fderiv ℝ (value φ)) :=
    fun m => hn (tsupport_fderiv_subset ℝ m)
  apply hx
  dsimp only
  rw [image_eq_zero_of_notMem_tsupport notin]
  rfl

theorem field_size (hK : IsCompact K) (b : ℕ) (v : L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ} {φ : Kernel e}, Supported K φ → SmallTest (b+1) A φ →
      SmallTest b (C*A) (testField law univ v φ) := by
  have sm := smooth_leftDeriv law contDiff_id v
  obtain ⟨B,hB,k⟩ := compact_jets sm hK b
  refine ⟨2^b*B,by positivity,fun {A φ} hs ha => ?_⟩
  apply SmallTest.of_support (hs.field law v) (mul_nonneg (by positivity) ha.nonneg)
  intro j hj x hx
  rw [field_chart,mul_right_comm]
  apply (norm_iteratedFDeriv_clm_apply ((value_smooth φ).fderiv_right (by simp)) sm x
    (by simp : (j : ℕ∞ω) ≤ ∞)).trans
  apply leibniz_bound hj (f := fun i => ‖iteratedFDeriv ℝ i (fderiv ℝ (value φ)) x‖)
    (g := fun i => ‖iteratedFDeriv ℝ i (leftDeriv e v id) x‖)
  · intro i hi
    rw [norm_iteratedFDeriv_fderiv]
    exact ⟨norm_nonneg _,ha _ (by omega) x⟩
  · exact fun i hi => ⟨norm_nonneg _,k i (hi.trans hj) x hx⟩

end QINilpotent.PaperI.Estimates
