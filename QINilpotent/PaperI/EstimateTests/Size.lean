module

public import QINilpotent.PaperI.EstimateTests.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Elementary calculus for the two test conditions. The support and
the number of derivatives are fixed before the choice of a test. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {b m : ℕ} {A B : ℝ} {K : Set L} {φ ψ : Kernel e}

/-- Uniform derivative bounds on a fixed compact set. -/
theorem compact_jets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : L → E} (hf : ContDiff ℝ ∞ f) (hK : IsCompact K) (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j ≤ b, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  choose D hD using fun j : ℕ =>
    hK.exists_bound_of_continuousOn (hf.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  obtain ⟨C,hC⟩ := ((Set.finite_Iic b).image D).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun j hj x hx =>
    (hD j x hx).trans ((hC (Set.mem_image_of_mem _ hj)).trans (le_max_right _ _))⟩

theorem SmallTest.of_support (hs : Supported K φ) (hA : 0 ≤ A)
    (h : ∀ j ≤ b, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (value φ) x‖ ≤ A) : SmallTest b A φ := by
  intro j hj x
  by_cases hx : x ∈ K
  · exact h j hj x hx
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) j h))),
      norm_zero]
    exact hA

theorem exists_smallTest (φ : Kernel e) (b : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ SmallTest b C φ := by
  obtain ⟨C,hC,h⟩ := compact_jets (value_smooth φ) (value_compact φ).isCompact b
  exact ⟨C,hC,SmallTest.of_support Subset.rfl (zero_le_one.trans hC) h⟩

theorem SmallTest.add (h : SmallTest b A φ) (k : SmallTest b B ψ) :
    SmallTest b (A+B) (φ+ψ) := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (value φ + value ψ) x‖ ≤ _
  rw [iteratedFDeriv_add_apply ((value_smooth φ).of_le (by simp)).contDiffAt
    ((value_smooth ψ).of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h _ hj x) (k _ hj x))

theorem SmallTest.smul (h : SmallTest b A φ) (c : ℝ) :
    SmallTest b (|c| * A) (c • φ) := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (c • value φ) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((value_smooth φ).of_le (by simp)).contDiffAt,
    norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h _ hj x) (abs_nonneg _)

theorem SmallTest.scale (h : SmallTest b A φ) (hA : 0 < A) :
    SmallTest b 1 (A⁻¹ • φ) := by
  simpa only [abs_of_pos (inv_pos.mpr hA),inv_mul_cancel₀ hA.ne'] using h.smul A⁻¹

theorem SmallTest.neg (h : SmallTest b A φ) : SmallTest b A (-φ) := by
  have hh := h.smul (-1)
  rw [neg_one_smul ℝ φ] at hh
  simpa using hh

theorem SmallTest.zero (b : ℕ) (hA : 0 ≤ A) : SmallTest b A (0 : Kernel e) := by
  apply SmallTest.of_support (Supported.zero ∅) hA
  simp

theorem Supported.neg (h : Supported K φ) : Supported K (-φ) := by
  have hh := h.smul (-1)
  rw [neg_one_smul ℝ φ] at hh
  simpa using hh

variable [MeasurableSpace L] {ν : Measure L}

theorem Cancels.neg (h : Cancels ν m φ) : Cancels ν m (-φ) := by
  have hh := h.smul (-1)
  rw [neg_one_smul ℝ φ] at hh
  simpa using hh

variable [BorelSpace L] [IsAddHaarMeasure ν]

theorem Cancels.mass_eq (h : Cancels ν (m+1) φ) : mass ν φ = 0 := by
  have eq : density ν (continuous_const (y := (1 : ℂ))) φ = 0 := h _ (.const _ _)
  rw [density_const,smul_eq_zero] at eq
  exact eq.resolve_right one_ne_zero

variable [FiniteDimensional ℝ L]

theorem Cancels.add (h : Cancels ν m φ) (k : Cancels ν m ψ) : Cancels ν m (φ+ψ) := by
  intro p hp
  change density ν hp.smooth.continuous (φ+ψ) = 0
  rw [map_add,show density ν hp.smooth.continuous φ = 0 from h _ hp,
    show density ν hp.smooth.continuous ψ = 0 from k _ hp,zero_add]

theorem Cancels.sub (h : Cancels ν m φ) (k : Cancels ν m ψ) : Cancels ν m (φ-ψ) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

end QINilpotent.PaperI.Estimates
