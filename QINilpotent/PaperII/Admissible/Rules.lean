module

public import QINilpotent.PaperII.Admissible.Divergence

/-! Calculus for horizontal derivatives of locally Lipschitz maps.
Only finitely many ordinary line derivatives are needed at each point. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : G → E}

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem mul_local (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) :=
  (show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) by fun_prop).locallyLipschitz.comp
    (hf.prodMk hg)

omit [MeasurableSpace G] [BorelSpace G] [IsHaarMeasure μ]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem local_smooth (H : Stratified e D i c) (hu : Weak.smooth e u) : LocallyLipschitz u := by
  have sm : ContDiff ℝ ∞ (u ∘ e.exp) := hu
  simpa only [Function.comp_def,e.exp.apply_symm_apply] using!
    (sm.of_le (m := 1) (by simp)).locallyLipschitz.comp H.log_local

variable [FiniteDimensional ℝ E]

theorem basis_ae (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hu : LocallyLipschitz u) :
    ∀ᵐ x ∂μ, ∀ j, HasDerivAt (Stratified.along e (i (finBasis ℝ V j)) u x)
      (diff e i u x (finBasis ℝ V j)) 0 := by
  simp_rw [diff_basis]
  exact ae_all_iff.mpr fun j => H.slope_ae μ _ hu

theorem diff_mul (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, diff e i (fun x => f x * g x) x = g x • diff e i f x + f x • diff e i g x := by
  filter_upwards [basis_ae H μ hf,basis_ae H μ hg] with x a b
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,
    smul_eq_mul,mul_comm (g x)]
  simpa only [Stratified.along,zero_smul,e.zero,mul_one] using! ((a j).fun_mul (b j)).deriv

theorem diff_sub (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hu : LocallyLipschitz u) (hw : LocallyLipschitz w) :
    ∀ᵐ x ∂μ, diff e i (fun x => u x - w x) x = diff e i u x - diff e i w x := by
  filter_upwards [basis_ae H μ hu,basis_ae H μ hw] with x a b
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis]
  exact ((a j).sub (b j)).deriv

theorem chain (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (hu : LocallyLipschitz u)
    {P : E → Z} (h : Differentiable ℝ P) :
    ∀ᵐ x ∂μ, diff e i (P ∘ u) x = (fderiv ℝ P (u x)).toLinearMap.comp (diff e i u x) := by
  filter_upwards [basis_ae H μ hu] with x a
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis]
  have z := (h _).hasFDerivAt.comp_hasDerivAt _ (a j)
  simpa only [Stratified.along,zero_smul,e.zero,mul_one] using! z.deriv

end QINilpotent.PaperII.Admissible
