module

public import QINilpotent.PaperII.Polynomial.Coefficients

/-! Express a constant derivative as a divergence in the invariant
frame. Transposition yields the same formula on functionals. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

open FiniteType

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] {Ω : Set G}

theorem left_value (law : smoothLaw e) (v x : L) (φ : Test e Ω) :
    leftDeriv e v (value φ) x = value (testField law Ω v φ) x := by
  have eq : value φ ∘ e.exp.symm = φ.val := by
    funext y
    simp [value]
  rw [leftDeriv,eq]
  rfl

omit [IsTopologicalGroup G] in
theorem scalar_left_mul (law : smoothLaw e) {p q : L → ℝ} (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) (v x : L) :
    leftDeriv e v (fun z => p z * q z) x =
      leftDeriv e v p x * q x + p x * leftDeriv e v q x := by
  have d := (left_at law hp v x).mul (left_at law hq v x)
  have unit : e.product (x,(0 : ℝ) • v) = x := by simp [ExpChart.product,e.zero]
  rw [unit] at d
  exact (left_at law (hp.mul hq) v x).unique d

variable [FiniteDimensional ℝ L] (H : Stratified e D i c) {u : L} {m : ℕ}

omit [FiniteDimensional ℝ L] in
theorem stratifiedLaw (H : Stratified e D i c) : smoothLaw e := H.smooth

theorem test_frame (hu : u ∈ stratum e i m) (φ : Test e Ω) :
    ordinary u φ =
      ∑ j ∈ Finset.range c, ∑ k, testField (stratifiedLaw H) Ω (axisLayer H j k)
        (timesTest (coeff_smooth H u j k) φ) := by
  apply value_ext
  intro x
  rw [ordinary_value]
  refine (expand_ordinary H (value_smooth φ) u x).trans ?_
  rw [value_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← left_value,funext (timesTest_value _ _),scalar_left_mul H.smooth (coeff_smooth H u j k)
    (value_smooth φ),coeff_drop H hu,zero_mul,zero_add,smul_eq_mul]

theorem weak_frame (hu : u ∈ stratum e i m) (F : Functional e Ω) :
    weakOrd e Ω u F =
      ∑ j ∈ Finset.range c, ∑ k, times (coeff_smooth H u j k)
        (weakField (stratifiedLaw H) Ω (axisLayer H j k) F) := by
  apply LinearMap.ext
  intro φ
  rw [weakOrd_apply,test_frame H hu]
  simp only [LinearMap.sum_apply,times_apply,weakField_apply,_root_.map_sum,
    Finset.sum_neg_distrib]

include H in
theorem convert_step {F : Functional e Ω} {n : ℕ}
    (h : ∀ j v, v ∈ stratum e i j →
      killed (weakOrd e Ω) (n-j) (weakField (stratifiedLaw H) Ω v F)) :
    killed (weakOrd e Ω) (n+1) F := by
  apply killed_layers H
  intro m u hu
  rw [weak_frame H hu]
  apply killed.sum
  intro j _
  apply killed.sum
  intro k _
  have bd := h j (axisLayer H j k) (H.layer_mem _ _)
  by_cases le : j ≤ n
  · exact killed_times H _ (coeff_scales H hu j k) bd (by omega)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge le)] at bd
    rw [bd.eq_zero,map_zero]
    exact killed.zero _ _

end QINilpotent.PaperII.Weak
