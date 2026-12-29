module

public import QINilpotent.PaperI.EstimateRapid.Schwartz

/-! The zeroth-parameter bound is equivalent to boundedness in Schwartz
space. A fixed continuous linear operator therefore preserves it. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {I : Type*} {z : I → ℝ} {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem rapid_bounded {f : I → 𝓢(E, F)} :
    Rapid (fun _ : I => 0) (fun i => (f i : E → F)) ↔
      Bornology.IsVonNBounded ℝ (range f) := by
  constructor
  · intro h
    apply (schwartz_withSeminorms ℝ E F).isVonNBounded_iff_seminorm_bounded.mpr
    rintro ⟨k,n⟩
    obtain ⟨d,hd⟩ := h.bound k n
    simp only [abs_zero,add_zero] at hd
    refine ⟨2^d+1,by positivity,?_⟩
    rintro _ ⟨i,rfl⟩
    refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (f i)
      (by positivity : 0 ≤ (2:ℝ)^d) ?_) (by linarith)
    intro x
    exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k)
      (norm_nonneg _)).trans (hd i n le_rfl x)
  intro h
  apply Rapid.of_bound (fun i => (f i).smooth')
  intro k n
  obtain ⟨C,hC,h⟩ :=
    (schwartz_withSeminorms ℝ E F).isVonNBounded_iff_finset_seminorm_bounded.mp h
      (Finset.Iic (k,n))
  refine ⟨0,2^k*C, fun i x => ?_⟩
  rw [pow_zero,mul_one]
  exact (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k,n))
    le_rfl le_rfl (f i) x).trans
    (mul_le_mul_of_nonneg_left (h _ (mem_range_self i)).le (by positivity))

theorem Rapid.clm {f : I → 𝓢(E, F)} (h : Rapid (fun _ : I => 0) (fun i => (f i : E → F)))
    (T : 𝓢(E, F) →L[ℝ] 𝓢(E, W)) :
    Rapid (fun _ : I => 0) (fun i => (T (f i) : E → W)) := by
  apply (rapid_bounded (f := fun i => T (f i))).mpr
  rw [← Function.comp_def T f,Set.range_comp]
  exact ((rapid_bounded (f := f)).mp h).image T

end QINilpotent.PaperI.Estimates
