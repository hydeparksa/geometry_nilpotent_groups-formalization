module

public import QINilpotent.PaperII.RowCriterion.Transverse
public import QINilpotent.PaperII.RowCriterion.Lipschitz
public import QINilpotent.PaperII.Planes.Orbit

/-! A transverse projected embedding satisfying every row criterion
meets the hypotheses of the extension lemma. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation
open QINilpotent.PaperII.Planes Orbit

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]
    {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {e' : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {K : Stratified e' D' j c'} [LocallyCompactSpace N] [IsIsometricSMul N N]
    {π : N →* G} {f : G → N} {k l : ℝ≥0}

theorem eligible (H : Stratified e D i c) (K : Stratified e' D' j c')
    (p : Flow.Graded e i e' j π (proj d 0)) (l : LocallyLipschitz f)
    (b : ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d H μ a)
    (h : ∀ᵐ x ∂μ, plane H K f x ∈ orbit J (d.row 0) ∧
      Transverse (d.row 0) (plane H K f x)) :
    ∃ (P : G → E) (s : Set G), Eligible H K μ f π (proj d 0) P s := by
  obtain ⟨_,u⟩ := lip H K p
  obtain ⟨_,t⟩ := K.horizontal.proj_lip
  obtain ⟨v,q⟩ := transverse H μ (u.locallyLipschitz.comp l) (t.locallyLipschitz.comp l)
    (fun x => (p.horizontal H K (f x)).symm) h
  obtain ⟨s,P,w,o,z,r,m⟩ := q.branch b
  exact ⟨P,s,⟨p,z,r⟩,q.nonsingular,w,o,m⟩

end QINilpotent.PaperII.RowCriterion
