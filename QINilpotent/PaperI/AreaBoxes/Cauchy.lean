module

public import QINilpotent.PaperI.AreaBoxes.Quadratic

/-! Cauchy–Schwarz on a compact box for a product against a variable test. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsFiniteMeasureOnCompacts ν] {B : Set G} {f g : G → Hilbert μ}
    {F U : ℕ → G → Hilbert μ}

noncomputable def boxRoot (ν : Measure G) (B : Set G) (f : G → Hilbert μ) (ω : Ω) : ℝ :=
  Real.sqrt ((∫ y in B, product (f y) (f y) ∂ν : Hilbert μ) ω)

omit [MetricSpace G] [BorelSpace G] in
theorem boxRoot_nonneg (ν : Measure G) (B : Set G) (f : G → Hilbert μ) (ω : Ω) :
    0 ≤ boxRoot ν B f ω := Real.sqrt_nonneg _

omit [MetricSpace G] [BorelSpace G] in
theorem boxRoot_meas (ν : Measure G) (B : Set G) (f : G → Hilbert μ) :
    AEStronglyMeasurable (boxRoot ν B f) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable

variable [IsProbabilityMeasure μ]

theorem box_cauchy (hB : IsCompact B) (hf : Regular f) (hg : Regular g) :
    ∀ᵐ ω ∂μ, |(∫ y in B, |product (f y) (g y)| ∂ν : Hilbert μ) ω| ≤
      boxRoot ν B f ω * boxRoot ν B g ω := by
  apply quadratic_bound (integral_nonneg (fun y => product_nonneg (hf.all y)))
  intro t
  have a := (hf.product hf).continuous.continuousOn.integrableOn_compact (μ := ν) hB
  have b := (abs_cont (hf.product hg).continuous).continuousOn.integrableOn_compact (μ := ν) hB
  have c := (hg.product hg).continuous.continuousOn.integrableOn_compact (μ := ν) hB
  erw [← integral_smul,← integral_smul,← integral_add (a.smul (t*t)) (b.smul (2*t)),
    ← integral_add ((a.smul (t*t)).add (b.smul (2*t))) c]
  exact integral_nonneg fun y => product_quadratic (hf.all y) (hg.all y) t

variable [Group G] {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {K : Set L} {φ : Kernel e}

theorem pair_cauchy (hf : Regular f) (hg : Regular g) (hK : IsCompact K)
    (hs : Supported K φ) (ha : SmallTest 0 1 φ) :
    ∀ᵐ ω ∂μ, |pair ν (fun y => product (f y) (g y)) (hf.product hg).continuous φ ω| ≤
      boxRoot ν (e.exp '' K) f ω * boxRoot ν (e.exp '' K) g ω := by
  filter_upwards [abs_le_ae (pair_major ν (hf.product hg).continuous hK hs ha),
    box_cauchy (ν := ν) (hK.image e.exp.continuous) hf hg] with ω hb hc
  exact hb.trans ((le_abs_self _).trans hc)

end QINilpotent.PaperI.Areas
