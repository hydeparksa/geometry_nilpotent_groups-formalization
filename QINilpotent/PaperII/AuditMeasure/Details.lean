module

public import QINilpotent.PaperII.AuditMeasure.Theorem
public import QINilpotent.PaperII.AuditLeaf.Coset
public import QINilpotent.PaperII.Flow.Extension

/-! The two extension statements use a Borel representative of a Haar
measurable set. Both the measure and the signed image survive the replacement. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Short
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    {Φ : ℝ × N → N}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {f : G → N} {ρ : G → ℝ} {φ : N → ℝ} {s : Set G}
    [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N]
    {k l : ℝ≥0}

    {ι : G →* N} {F : G → G}

theorem extend (a : LipschitzWith k f) (z : AntilipschitzWith l f)
    (q : Nonsingular e D μ (π ∘ f)) (w : AdmissibleSet H μ (π ∘ f) s) (o : 0 < μ s)
    (b : Flow.Graph H d j π A P)
    (r : ∀ᵐ x ∂μ, x ∈ s → K.horizontal.p (f x) = P (π (f x))) :
    Flow.Global H K f π P := by
  obtain ⟨t,m,h,l⟩ := w.representative
  exact Flow.extend a z q l ((measure_congr h).symm ▸ o) b (r.mono fun _ k j => k (m j))

theorem signed_coset (hf : LocallyLipschitz f) (emb : IsEmbedding f)
    (hi : Continuous ι) (li : LocallyLipschitz (ι ∘ F))
    (n : Contributes μ e D F s) (w : AdmissibleSet H μ F s) (g : ProperGrowth F)
    (t : ∀ᵐ x ∂μ, x ∈ s →
      diff e i (K.horizontal.p ∘ f) x = diff e i (K.horizontal.p ∘ (ι ∘ F)) x) :
    Function.Surjective F ∧ ∃ n : N, range f = {m | n⁻¹ * m ∈ ι.range} := by
  obtain ⟨u,m,h,p⟩ := w.representative
  obtain ⟨φ,v⟩ := n
  exact endleaf_coset hf emb hi li ⟨φ,by rw [Measure.restrict_congr_set h]; exact v⟩ p g
    (t.mono fun _ k j => k (m j))

end QINilpotent.PaperII.Audit
