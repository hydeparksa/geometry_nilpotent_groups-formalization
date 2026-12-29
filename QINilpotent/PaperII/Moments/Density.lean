module

public import QINilpotent.PaperII.ChartPolynomial.Preimage
public import QINilpotent.PaperII.Fibres.Identity
public import QINilpotent.PaperII.Polynomial.Criterion

/-! The signed zeroth and first moments on one pair of domains.
All integrals in the source use the same signed Jacobian. -/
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

structure Data (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s U W : Set G) : Prop where
  law : Law H μ F s
  window : Window F U W

variable (d : Data H μ F s U W)

include d in
theorem Data.int (hg : Continuous g) (φ : Test e W) :
    Integrable (fun x => φ.val (F x) * (g x * signed e D F x)) (μ.restrict (s ∩ U)) :=
  restrict_int d.window.compact _
    (((signed_local H μ d.law.lip).continuous_mul hg).continuous_mul
      ((test_cont φ).comp d.law.lip.continuous))

noncomputable def Data.moment (hg : Continuous g) : Functional e W where
  toFun φ := ((∫ x in s ∩ U, φ.val (F x) * (g x * signed e D F x) ∂μ : ℝ) : ℂ)
  map_add' φ ψ := by
    change ((∫ x in s ∩ U, (φ.val (F x)+ψ.val (F x)) * (g x * signed e D F x) ∂μ : ℝ) : ℂ) = _
    simp only [add_mul,integral_add (d.int hg φ) (d.int hg ψ),Complex.ofReal_add]
  map_smul' t φ := by
    change ((∫ x in s ∩ U, (t * φ.val (F x)) * (g x * signed e D F x) ∂μ : ℝ) : ℂ) = _
    simp only [mul_assoc,integral_const_mul,Complex.ofReal_mul,Complex.real_smul]
    rfl

theorem Data.moment_apply (hg : Continuous g) (φ : Test e W) :
    d.moment hg φ = ((∫ x in s ∩ U, φ.val (F x) * (g x * signed e D F x) ∂μ : ℝ) : ℂ) := rfl

theorem Data.partial (hg : LocallyLipschitz g) (v : V) (φ : Test e W) :
    horizontal (stratifiedLaw H) W i v (d.moment hg.continuous) φ =
      ((∫ x in s ∩ U, φ.val (F x) * Admissible.diff e i g x (H.cofactorField F v x) ∂μ : ℝ) : ℂ) := by
  rw [d.window.parts d.law φ hg v,Complex.ofReal_neg]
  rfl

def Density (_ : Data H μ F s U W) (g p : G → ℝ) : Prop :=
  ∀ φ : Test e W, (∫ x in s ∩ U, φ.val (F x) * (g x * signed e D F x) ∂μ) =
    ∫ y, φ.val y * p y ∂μ

end QINilpotent.PaperII.Moments
