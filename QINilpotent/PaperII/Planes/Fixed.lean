module

public import QINilpotent.PaperII.Planes.Available

/-! The image planes agree almost everywhere. The graph map for a
single good projection is therefore constant on the entire base. -/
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

noncomputable def plane (_H : Stratified e D i c) (K : Stratified d D' j c')
    (f : G → N) (x : G) := LinearMap.range (diff e i (K.horizontal.p ∘ f) x)

def Seen (H : Stratified e D i c) (K : Stratified d D' j c') (μ : Measure G) (f : G → N) :=
  ∀ᵐ x ∂μ, finrank ℝ (plane H K f x) = finrank ℝ V ∧ visible H K f (plane H K f x)

theorem Good.planes (p : Good H K f A) (a : LocallyLipschitz f) (l : LocallyLipschitz (p.proj ∘ f))
    (h : Seen H K μ f) :
    ∀ᵐ x ∂μ, plane H K f x = LinearMap.range (p.frame (p.proj (f x))) := by
  have t := tangent_of_match a (Law.all H μ l) p.graph.poly.smooth
    (K := K) (ae_of_all _ fun x _ => p.global.agree x)
  filter_upwards [t,h] with x u m
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [plane,u (mem_univ _)]
    exact LinearMap.range_comp_le_range _ _
  · rw [m.1,LinearMap.finrank_range_of_inj (p.injective _)]

theorem Good.fixed (p : Good H K f A) (a : LocallyLipschitz f) (l : LocallyLipschitz (p.proj ∘ f))
    (h : Seen H K μ f) (y : G) : p.frame y = p.frame 1 := by
  have w : ∀ᵐ x ∂μ, visible H K f (LinearMap.range (p.frame (p.proj (f x)))) := by
    filter_upwards [h,p.planes a l h] with x u z
    rw [← z]
    exact u.2
  obtain ⟨x,hx⟩ := w.exists
  have eq (z : G) (v : V) : p.frame z v = p.frame (p.proj (f x)) v := by
    obtain ⟨a,rfl⟩ := p.global.onto z
    have cp := ((p.polynomial.eval v).smooth.continuous.comp l.continuous)
    apply closure_minimal _ (isClosed_eq cp continuous_const)
      ((dense_of_ae w) a)
    exact fun _ u => LinearMap.congr_fun (p.ext_frame u hx) v
  exact LinearMap.ext fun v => (eq y v).trans (eq 1 v).symm

end QINilpotent.PaperII.Planes
