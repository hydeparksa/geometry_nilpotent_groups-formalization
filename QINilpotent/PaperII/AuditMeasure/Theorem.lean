module

public import QINilpotent.PaperII.AuditMeasure.Equation
public import QINilpotent.PaperII.AuditCharts.Statements
public import QINilpotent.PaperII.Quarter.Planes

/-! The two commuting-plane criteria in §§9–10, expressed with independent
pairs. The choice of partner and complex structure can vary with the first
vector. The exceptional set need only be null for each individual pair. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible
open QINilpotent.PaperII.Fibres ChartPolynomial FiniteType
open Moments Separation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {s : Set G} {S : Set V}

theorem flux {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}
    (a : SignedEquation H μ F s X R g u) (r : 3 ≤ finrank ℝ V)
    (w : Submodule.span ℝ S = ⊤)
    (p : ∀ y ∈ S, ∃ x, LinearIndependent ℝ ![x,y] ∧ e.ad (i x) (i y) = 0)
    {q : ℝ} (k : 0 < q) (b : ∀ v x, ‖X v x‖ ^ 2 = q * ‖v‖ ^ 2 * ‖x‖ ^ 2) :
    NoRankOne X ∧ Splits H μ F s X R g u := by
  have t : Projection.Spans e i := by
    refine top_unique (w ▸ Submodule.span_mono ?_ : _ ≤ Submodule.span ℝ (Projection.directions e i))
    intro y m
    obtain ⟨x,h,d⟩ := p y m
    exact HighestSpace.direction H h d
  have j : Projection.Scaled X := fun v n => ⟨_,mul_pos k (sq_pos_of_pos (norm_pos_iff.mpr n)),b v⟩
  obtain ⟨_,m,z,h⟩ := a.representative
  exact (Projection.flux_separate r t j h).imp_right (enlarge m z)

theorem complex (H : Stratified e D i c) (a : bilipschitz e i F)
    (w : Submodule.span ℝ S = ⊤)
    (d : ∀ x ∈ S, ∃ y : V, ∃ J : V →ₗ[ℝ] V, LinearIndependent ℝ ![x,y] ∧
      e.ad (i x) (i y) = 0 ∧ (∀ z, J (J z) = -z) ∧
      ∀ᵐ g ∂μ, ∀ A, blockAt H.horizontal F g A → A y = J (A x) ∨ A y = -J (A x)) :
    chartAffine e i F := by
  obtain ⟨B,_,_,rfl,hf,hi⟩ := equivalence H a
  apply to_chart H
  apply EntirePlane.mult_complex (μ := μ) H hf hi w
  intro x m
  obtain ⟨y,J,h,k,s,g⟩ := d x m
  refine ⟨HighestSpace.plane x y,J.toContinuousLinearMap,HighestSpace.plane_one x y,
    Quarter.injective h,HighestSpace.flat H k,s,?_⟩
  filter_upwards [g,Energy.full_blocks H μ hf hi] with z u h'
  obtain ⟨A,_,l⟩ := h'
  rw [HighestSpace.plane_I,HighestSpace.plane_one]
  exact ⟨A.toLinearMap,l,(map_ne_zero_iff A A.injective).mpr (h.ne_zero 0),u _ l⟩

end QINilpotent.PaperII.Audit
