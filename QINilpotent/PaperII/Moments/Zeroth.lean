module

public import QINilpotent.PaperII.Moments.Density

/-! The signed zeroth moment has constant density on a connected
target domain. No normalisation or sign assertion is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Moments
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType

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
variable {d : Data H μ F s U W} {p q : G → ℝ} {a₀ : ℝ}

theorem real_density [MeasurableSpace L] [BorelSpace L] {hg : Continuous g} {r : L → ℂ}
    (t : Represents (μ.map e.exp.symm) (d.moment hg) r) :
    Density d g (fun y => (r (e.exp.symm y)).re) := by
  have := haar_log e D μ H.smooth
  intro φ
  rw [integral_chart μ e (fun y => φ.val y * (r (e.exp.symm y)).re)]
  have z := congrArg Complex.re (t.2 φ)
  rw [d.moment_apply,Complex.ofReal_re,
    ← show _ = Complex.re _ from integral_re
      (pairing_integrable (μ.map e.exp.symm) φ t.1.continuous)] at z
  simpa only [e.exp.symm_apply_apply,value,RCLike.smul_re,smul_eq_mul] using! z

theorem vanishing (d : Data H μ F s U W) (v : V) :
    horizontal (stratifiedLaw H) W i v (d.moment (continuous_const (y := (1:ℝ)))) = 0 := by
  apply LinearMap.ext
  intro φ
  rw [Weak.horizontal,LinearMap.comp_apply,weakField_apply,d.moment_apply,testField_val]
  simp only [one_mul,d.window.constant d.law,Complex.ofReal_zero,neg_zero,LinearMap.zero_apply]

theorem zeroth (d : Data H μ F s U W) : ∃ t : ℝ, Density d (fun _ => 1) (fun _ => t) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  have l : killed (horizontal (stratifiedLaw H) W i) 1
      (d.moment (continuous_const (y := (1:ℝ)))) := by
    refine killed.of_step fun v => ?_
    rw [vanishing]
    exact .zero _ _
  have j := ordinary_bound H l
  obtain ⟨t,z⟩ := constant_of_weakOrd (μ.map e.exp.symm) d.window.target d.window.connected
    (fun v => (j.step v).eq_zero)
  exact ⟨t.re,real_density z⟩

omit [BorelSpace G] [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [SecondCountableTopology G] [FiniteDimensional ℝ V] in
theorem Density.times (z : Density d (fun _ => 1) (fun _ => a₀)) (h : Weak.smooth e p) :
    Density d (fun x => p (F x)) (fun y => p y * a₀) := by
  intro φ
  have m (y) : (timesTest h φ).val y = p y * φ.val y := by
    obtain ⟨x,rfl⟩ := e.exp.surjective y
    exact timesTest_value h φ x
  have b := z (timesTest h φ)
  simp_rw [m,one_mul] at b
  simp_rw [mul_left_comm (φ.val _) (p _),← mul_assoc]
  exact b

end QINilpotent.PaperII.Moments
