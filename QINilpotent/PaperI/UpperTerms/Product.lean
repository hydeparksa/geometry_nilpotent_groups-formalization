module

public import QINilpotent.PaperI.UpperTerms.Split

/-! A first reading against a shifted stationary field of all polynomial moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {d s : ℝ} {S : Action G (Hilbert μ)}
    {R : Potential S T} [IsProbabilityMeasure μ] [MeasurableSpace G] [BorelSpace G]
    {ν : Measure G} [IsFiniteMeasureOnCompacts ν] [MeasurableSpace L]

theorem lower_product {l : Dual ℝ U} (box : BoxCost s (sample σ (R.row l)))
    {b : Ω → ℝ} (hb : PolyMoments μ b) (lt : s < d) :
    Paid e ν σ μ d (fun g ω => l (R.f g ω) * b (R.P.shift g ω)) := by
  let y := asField hb.all
  have he : ⇑y =ᵐ[μ] b := asField_ae _
  have hy : PolyMoments μ y := hb.congr he.symm
  let A (n : ℕ) (g : G) := Areas.product (sample σ (R.row l) n g) (shifted σ S y n g)
  have ha (n : ℕ) : Continuous (A n) := (((R.regular l).comp (σ.cont (n:ℤ))).product
    (shifted_regular σ R.P R.strong hy.all n)).continuous
  refine ⟨A,ha,fun n g => ?_,?_⟩
  · exact (product_ae ((R.regular l).all _) (R.P.all _ hy.all)).trans ((R.row_ae l _).mul
      ((R.P.apply _ _).trans ((R.P.mp _).quasiMeasurePreserving.ae_eq_comp he)))
  have h : BoxCost s A := by
    intro K hK
    have H := (box K hK).product ((CostOn.fixed hy K).shift R.P (fun n g => σ.act n g))
    rwa [add_zero] at H
  exact ((h.weak ν ha).strict _ lt).high

end QINilpotent.PaperI.Upper
