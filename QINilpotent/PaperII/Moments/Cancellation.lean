module

public import QINilpotent.PaperII.Moments.Zeroth

/-! On the controlled fibres the zeroth density does not vanish,
and division by it recovers every continuous scalar coordinate. -/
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

def Positive (μ : Measure G) (F : G → G) (s U W : Set G) : Prop :=
  ∃ᵐ x ∂μ, x ∈ s ∧ Fits F U W x

theorem Density.nonzero (z : Density d (fun _ => 1) (fun _ => a₀))
    (h : Nonsingular e D μ F) (t : Positive μ F s U W) : a₀ ≠ 0 := by
  rintro rfl
  have v : Vanishes e (μ.restrict (s ∩ U)) F (signed e D F) W := by
    intro φ
    simpa using z φ
  have u := d.window.recover d.law.lip.continuous d.law.measurable
    (signed_local H μ d.law.lip) v
  apply t
  filter_upwards [u,h] with x a b
  exact fun q => b (a q.1 q.2)

theorem Density.equal (k : Density d g p) (l : Density d f p)
    (h : Nonsingular e D μ F) (hg : Continuous g) (hf : Continuous f) :
    ∀ᵐ x ∂μ, x ∈ s → Fits F U W x → g x = f x := by
  have v : Vanishes e (μ.restrict (s ∩ U)) F (fun x => (g x - f x) * signed e D F x) W := by
    intro φ
    simp_rw [sub_mul,mul_sub]
    rw [integral_sub (d.int hg φ) (d.int hf φ),k φ,l φ,sub_self]
  have u := d.window.cancel d.law.lip.continuous d.law.measurable
    (signed_local H μ d.law.lip) h (hg.sub hf) v
  filter_upwards [u] with x a b c
  exact sub_eq_zero.mp (a b c)

theorem Density.recover (z : Density d (fun _ => 1) (fun _ => a₀))
    (h : Nonsingular e D μ F) (t : Positive μ F s U W) (hg : Continuous g)
    (k : Density d g p) (m : IsPoly e p) :
    ∀ᵐ x ∂μ, x ∈ s → Fits F U W x → g x = p (F x) / a₀ := by
  have n := z.nonzero h t
  have r : Weak.smooth e (fun x => p x / a₀) := m.smooth.div_const _
  have j := z.times r
  simp only [div_mul_cancel₀ _ n] at j
  exact k.equal j h hg (r.continuous.comp d.law.lip.continuous)

end QINilpotent.PaperII.Moments
