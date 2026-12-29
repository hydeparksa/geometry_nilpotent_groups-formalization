module

public import QINilpotent.PaperI.EstimateTests.Size

/-! Ordinary moments under affine substitutions. Compact averages are
taken coefficient by coefficient, with no change of degree. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {m : ℕ} {p : L → ℂ}

/-- Pull an ordinary polynomial back along an affine map. -/
theorem affine_poly {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (hp : Poly m p) (a : L) (T : M →ₗ[ℝ] L) : Poly m (fun x => p (a + T x)) := by
  induction hp with
  | zero => exact .zero _
  | const => exact .const _ _
  | add _ _ h k => exact .add h k
  | mul l hp h =>
    simp only [map_add,add_smul]
    exact .add ((h.smul (l a)).weaken) (.mul (l.comp T) h)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    [FiniteDimensional ℝ L] {S : Set Y} {a : Y → L} {b f : Y → ℝ}

theorem integrable_average (hS : IsCompact S) (ha : Continuous a) (hb : Continuous b)
    (hf : Continuous f) (hp : Poly m p) (x : L) :
    IntegrableOn (fun y => f y • p (a y + b y • x)) S μ :=
  (hf.smul (hp.smooth.continuous.comp
    (ha.add (hb.smul continuous_const)))).continuousOn.integrableOn_compact hS

theorem poly_average (μ : Measure Y) [IsFiniteMeasureOnCompacts μ]
    (hS : IsCompact S) (ha : Continuous a) (hb : Continuous b)
    (hf : Continuous f) (hp : Poly m p) :
    Poly m (fun x => ∫ y in S, f y • p (a y + b y • x) ∂μ) := by
  induction hp generalizing f with
  | zero => simp only [smul_zero,integral_zero]; exact .zero _
  | const => exact .const _ _
  | add hp hq ih ik =>
    simp only [smul_add,integral_add (integrable_average hS ha hb hf hp _)
      (integrable_average hS ha hb hf hq _)]
    exact .add (ih hf) (ik hf)
  | @mul m l p hp ih =>
    let g (y : Y) := f y * l (a y)
    let k (y : Y) := f y * b y
    have hg : Continuous g := hf.mul (l.toContinuousLinearMap.continuous.comp ha)
    have hk : Continuous k := hf.mul hb
    have eq (x : L) (y : Y) : f y • (l (a y + b y • x) • p (a y + b y • x)) =
        g y • p (a y + b y • x) + l x • (k y • p (a y + b y • x)) := by
      rw [map_add,map_smul,smul_eq_mul,← mul_smul,mul_add,add_smul,← mul_smul,
        mul_left_comm (f y),mul_left_comm (l x)]
      simp only [g,mul_assoc,mul_comm (b y)]
    have rule (x : L) :
        (∫ y in S, f y • (l (a y + b y • x) • p (a y + b y • x)) ∂μ) =
        (∫ y in S, g y • p (a y + b y • x) ∂μ) +
          l x • (∫ y in S, k y • p (a y + b y • x) ∂μ) := by
      simp only [eq]
      have hI : IntegrableOn (fun y => l x • (k y • p (a y + b y • x))) S μ :=
        Integrable.smul (l x) (integrable_average hS ha hb hk hp x)
      rw [integral_add (integrable_average hS ha hb hg hp _) hI,integral_smul]
    simp only [rule]
    exact .add (ih hg).weaken (.mul l (ih hk))

end QINilpotent.PaperI.Estimates
