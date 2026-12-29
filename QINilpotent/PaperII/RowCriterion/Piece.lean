module

public import QINilpotent.PaperII.RowCriterion.Measurable

/-! The row criterion quantifies over all measurable parameters.
At each stage of the induction one positive piece suffices. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {s U W : Set G} {a b f : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {X : Z →ₗ[ℝ] V →ₗ[ℝ] E} {u : G → Z} {R : G → V →ₗ[ℝ] E} {g : G → E}

def Permits (H : Stratified e D i c) (μ : Measure G) (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Prop :=
  ∀ {F : G → G} {s : Set G} {R : G → V →ₗ[ℝ] E} {g : G → E} {u : G → Z},
    StronglyMeasurable u → Equation H μ F s X R g u → Splits H μ F s X R g u

theorem trivial [Subsingleton Z] (H : Stratified e D i c) (μ : Measure G)
    [IsHaarMeasure μ] (X : Z →ₗ[ℝ] V →ₗ[ℝ] E) : Permits H μ X :=
  fun _ h => no_parameter h

theorem advance (h : Permits H μ X) (j : Function.Injective X)
    (q : Equation H μ F s X R g u) (p : 0 < μ s) :
    ∃ (B : Branch H X R) (t : Set G), t ⊆ s ∧ Law H μ F t ∧ 0 < μ t ∧
      ∀ᵐ x ∂μ, x ∈ t → g x = B.P (F x) ∧ u x = B.Q (F x) := by
  obtain ⟨b,m,a⟩ := recover (finBasis ℝ V) (finBasis ℝ E) q j
  have r : Equation H μ F s X R g b := by
    refine ⟨q.law,q.nonsingular,q.lip,q.poly,?_⟩
    filter_upwards [q.identity,a] with x z e k
    rw [e k,z k]
  obtain ⟨T,U,c,_,v,w⟩ := h m r
  have ex : ∃ B ∈ T, 0 < μ (U B) := by
    by_contra! n
    have d : ∀ᵐ x ∂μ, x ∉ s := by
      have e (B) (j : B ∈ T) : ∀ᵐ x ∂μ, x ∉ U B := by
        simpa [ae_iff] using (nonpos_iff_eq_zero.mp (n B j))
      filter_upwards [(ae_ball_iff c).mpr e,v] with x f l k
      obtain ⟨B,hB,hx⟩ := l k
      exact f B hB hx
    exact p.ne' (by simpa [ae_iff] using d)
  obtain ⟨B,hB,t⟩ := ex
  obtain ⟨i,l,y⟩ := w B hB
  refine ⟨B,U B,i,l,t,?_⟩
  filter_upwards [a,y] with x e d z
  exact ⟨(d z).1,(e (i z)).symm.trans (d z).2⟩

end QINilpotent.PaperII.RowCriterion
