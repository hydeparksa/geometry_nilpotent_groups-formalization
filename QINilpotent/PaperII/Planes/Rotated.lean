module

public import QINilpotent.PaperII.Planes.Conclusion
public import QINilpotent.PaperII.Minimal.Automorphism

/-! Move a good postcomposition to the projection. This puts all
the lifted curves in the same embedded copy of the source. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] {k l : ℝ≥0}
    {a : E ≃ₗ[ℝ] E} {U : N ≃* N}

structure Eligible (H : Stratified e D i c) (K : Stratified d D' j c') (μ : Measure G) (f : G → N)
    (π : N →* G) (A : E →ₗ[ℝ] V) (P : G → E) (s : Set G) : Prop where
  graph : Flow.Graph H d j π A P
  nonsingular : Nonsingular e D μ (π ∘ f)
  law : Law H μ (π ∘ f) s
  pos : 0 < μ s
  agree : ∀ᵐ x ∂μ, x ∈ s → K.horizontal.p (f x) = P (π (f x))

variable {s : Set G}

theorem Eligible.available_of (h : Eligible H K μ f π A P s) (u : LipschitzWith k f)
    (v : AntilipschitzWith l f) : A.toContinuousLinearMap ∈ available H K f :=
  ⟨⟨π,P,h.graph,Flow.extend u v h.nonsingular h.law h.pos h.graph h.agree⟩,h.law.lip⟩

omit [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] [BorelSpace G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem Eligible.rotate (h : Eligible H K μ (U ∘ f) π A P s)
    (r : extendsBlock K.horizontal a U) :
    Eligible H K μ f (π.comp U.toMonoidHom) (A.comp a.toLinearMap) (a.symm ∘ P) s := by
  have g : Flow.Graded d j d j U.toMonoidHom a.toLinearMap := ⟨r.1.cont,r.2⟩
  refine ⟨⟨⟨h.graph.graded.cont.comp r.1.cont,?_⟩,h.graph.poly.map a.symm.toLinearMap,?_⟩,
    h.nonsingular,h.law,h.pos,?_⟩
  · intro w
    change π (U.toMonoidHom (d.exp (j w))) = _
    rw [g.lift,h.graph.graded.lift]
    rfl
  · intro x
    change A (a (a.symm (P x))) = _
    rw [a.apply_symm_apply,h.graph.right]
  · filter_upwards [h.agree] with x u m
    have t : a (K.horizontal.p (f x)) = P (π (U (f x))) :=
      (g.horizontal K K (f x)).symm.trans (u m)
    exact (a.eq_symm_apply.mpr t)

end QINilpotent.PaperII.Planes
