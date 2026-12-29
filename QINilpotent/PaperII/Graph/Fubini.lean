module

public import QINilpotent.PaperII.Graph.Restriction

/-! Right translation of the base point in each slice preserves
the product measure. This applies to measurable representatives
without making a common exceptional set of leaves. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E →L[ℝ] V}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν] {β : E → ℝ} {a : G → ℝ}

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem sheet_ae {S : G → Prop} (hp : ∀ᵐ x ∂μ, S x) :
    ∀ᵐ x ∂μ, ∀ᵐ t ∂ν, S (sheet e i T x t) := by
  let f (z : G × E) := sheet e i T z.1 z.2
  have cf : Continuous f := continuous_fst.mul (e.exp.continuous.comp
    (i.continuous_of_finiteDimensional.comp (T.continuous.comp continuous_snd)))
  have pres : QuasiMeasurePreserving f (μ.prod ν) μ :=
    .prod_of_left cf.measurable.aemeasurable (Eventually.of_forall fun t =>
      quasiMeasurePreserving_mul_right μ (e.exp (i (T t))))
  exact Measure.ae_ae_of_ae_prod (pres.ae hp)

omit [FiniteDimensional ℝ L] [IsIsometricSMul G G] in
theorem translate_prod [IsMulRightInvariant μ]
    (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : E →L[ℝ] V)
    (hb : Integrable β ν) (ha : Integrable a μ) :
    Integrable (fun z : G × E => β z.2 * a (sheet e i T z.1 z.2)) (μ.prod ν) ∧
    (∫ z, β z.2 * a (sheet e i T z.1 z.2) ∂μ.prod ν) = (∫ t, β t ∂ν) * ∫ x, a x ∂μ := by
  let f (t : E) (x : G) := sheet e i T x t
  have cf : Continuous (Function.uncurry f) := continuous_snd.mul (e.exp.continuous.comp
    (i.continuous_of_finiteDimensional.comp (T.continuous.comp continuous_fst)))
  have pres : MeasurePreserving (fun z : G × E => (z.2,f z.2 z.1)) (μ.prod ν) (ν.prod μ) :=
    ((MeasurePreserving.id ν).skew_product (g := f) cf.measurable
      (Eventually.of_forall fun _ => (measurePreserving_mul_right μ _).map_eq)).comp
        Measure.measurePreserving_swap
  have int : Integrable (fun z : G × E => β z.2 * a (sheet e i T z.1 z.2)) (μ.prod ν) := (pres.integrable_comp (hb.mul_prod ha).aestronglyMeasurable).mpr (hb.mul_prod ha)
  refine ⟨int,?_⟩
  rw [integral_prod_symm _ int]
  simp only [sheet,integral_const_mul,integral_mul_right_eq_self,integral_mul_const]

end QINilpotent.PaperII.Graph
