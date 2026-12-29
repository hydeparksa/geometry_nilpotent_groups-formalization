module

public import QINilpotent.PaperII.Flow.Image
public import QINilpotent.PaperII.Flow.Chain
public import QINilpotent.PaperII.Flow.Proper
public import QINilpotent.PaperII.ChartPolynomial.Preimage

/-! Paper II, red:extension. The polynomial identity propagates to
the entire embedded image. The horizontal differential identity on
the initial branch follows already from equality there. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial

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

structure Global (H : Stratified e D i c) (K : Stratified d D' j c') (f : G → N)
    (π : N →* G) (P : G → E) : Prop where
  agree : ∀ x, K.horizontal.p (f x) = P (π (f x))
  onto : Function.Surjective (π ∘ f)
  flows : ∀ v, ∃ Φ, Moves e i d j π P v Φ ∧ ∀ t n, n ∈ range f → Φ (t,n) ∈ range f

theorem extend (a : LipschitzWith k f) (z : AntilipschitzWith l f)
    (q : Nonsingular e D μ (π ∘ f)) (w : Law H μ (π ∘ f) s) (o : 0 < μ s)
    (b : Graph H d j π A P) (r : ∀ᵐ x ∂μ, x ∈ s → K.horizontal.p (f x) = P (π (f x))) :
    Global H K f π P := by
  let ρ := signed e D (π ∘ f)
  have g := closed a z
  have t := tangent_of_match a.locallyLipschitz w b.poly.smooth r
  have u := stationary a.locallyLipschitz g w t
  have c : LocallyIntegrable ρ (μ.restrict s) :=
    (Fibres.signed_local H μ w.lip).mono_measure restrict_le_self
  have m : ∀ᵐ x ∂μ.restrict s, ρ x ≠ 0 := ae_restrict_of_ae q
  obtain ⟨eq,sur⟩ := full K b g c m u (mt Measure.restrict_eq_zero.mp o.ne')
  refine ⟨?_,sur,fun v => ?_⟩
  · have cs : IsClosed {x | K.horizontal.p (f x) = P (π (f x))} := by
      obtain ⟨_,l⟩ := K.horizontal.proj_lip
      exact isClosed_eq (l.continuous.comp a.continuous)
        (b.poly.smooth.continuous.comp (b.graded.cont.comp a.continuous))
    have h := Measure.support_subset_of_isClosed (μ := μ.restrict s) cs
      ((ae_restrict_iff' w.measurable).mpr r)
    intro x
    have d : f x ∈ f '' (μ.restrict s).support := eq.symm ▸ mem_range_self x
    obtain ⟨y,hy,jy⟩ := d
    exact h (g.injective jy ▸ hy)
  · obtain ⟨Φ,h⟩ := b.complete K v
    exact ⟨Φ,h,by rw [← eq]; exact stay h K b g c m u⟩

end QINilpotent.PaperII.Flow
