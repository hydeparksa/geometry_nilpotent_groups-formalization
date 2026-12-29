module

public import QINilpotent.PaperII.Polynomial.Locality
public import QINilpotent.PaperII.Polynomial.LocalConstant
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Regular distributions in logarithmic coordinates, with respect
to an arbitrary additive Haar measure. Real tests suffice also for
complex distributions. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {Ω : Set G}
    [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
    {p q : L → ℂ} {F H : Functional e Ω}

def Represents (ν : Measure L) (F : Functional e Ω) (p : L → ℂ) : Prop :=
  ContDiff ℝ ∞ p ∧ ∀ φ, F φ = ∫ x, value φ x • p x ∂ν

theorem pairing_integrable (ν : Measure L) [IsAddHaarMeasure ν] (φ : Test e Ω)
    (hp : Continuous p) : Integrable (fun x => value φ x • p x) ν :=
  ((value_smooth φ).continuous.smul hp).integrable_of_hasCompactSupport
    (value_compact φ).smul_right

noncomputable def density (ν : Measure L) [IsAddHaarMeasure ν] (hp : Continuous p) :
    Functional e Ω where
  toFun φ := ∫ x, value φ x • p x ∂ν
  map_add' φ ψ := by
    exact (integral_congr_ae (ae_of_all _ (fun x => add_smul (value φ x) (value ψ x) (p x)))).trans
      (integral_add (pairing_integrable ν φ hp) (pairing_integrable ν ψ hp))
  map_smul' r φ := by
    exact (integral_congr_ae (ae_of_all _ (fun x => mul_smul r (value φ x) (p x)))).trans
      (integral_smul r _)

theorem density_const (ν : Measure L) [IsAddHaarMeasure ν] (c : ℂ) (φ : Test e Ω) :
    density ν (continuous_const (y := c)) φ = mass ν φ • c :=
  integral_smul_const _ _

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem Represents.zero : Represents ν (0 : Functional e Ω) (fun _ => 0) :=
  ⟨contDiff_const,by simp⟩

theorem Represents.add (h : Represents ν F p) (k : Represents ν H q) :
    Represents ν (F+H) (fun x => p x + q x) := by
  refine ⟨h.1.add k.1,fun φ => ?_⟩
  simp only [LinearMap.add_apply,h.2,k.2,smul_add]
  exact (integral_add (pairing_integrable ν φ h.1.continuous)
    (pairing_integrable ν φ k.1.continuous)).symm

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem Represents.smul (h : Represents ν F p) (r : ℝ) :
    Represents ν (r • F) (fun x => r • p x) := by
  refine ⟨(contDiff_const (c := r)).smul h.1,fun φ => ?_⟩
  rw [LinearMap.smul_apply,h.2,← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun x => smul_comm _ _ _)

omit [BorelSpace L] [IsAddHaarMeasure ν] in
theorem Represents.times (h : Represents ν F p) {f : L → ℝ} (hf : ContDiff ℝ ∞ f) :
    Represents ν (times hf F) (fun x => f x • p x) := by
  refine ⟨hf.smul h.1,fun φ => ?_⟩
  simp only [times_apply,h.2,timesTest_value,mul_smul,smul_comm (f _)]

theorem Represents.partial [FiniteDimensional ℝ L] (h : Represents ν F p) (v : L) :
    Represents ν (weakOrd e Ω v F) (direction v p) := by
  refine ⟨smooth_direction h.1 v,fun φ => ?_⟩
  have int : Integrable (fun x => fderiv ℝ (value φ) x v • p x) ν := by
    simpa only [ordinary_value] using pairing_integrable ν (ordinary v φ) h.1.continuous
  rw [weakOrd_apply,h.2]
  simp only [ordinary_value]
  exact (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable int
    (pairing_integrable ν φ (smooth_direction h.1 v).continuous)
    (pairing_integrable ν φ h.1.continuous)
    (fun x _ => (value_smooth φ).differentiable (by simp) x)
    (fun x _ => h.1.differentiable (by simp) x)).symm

end QINilpotent.PaperII.Weak
