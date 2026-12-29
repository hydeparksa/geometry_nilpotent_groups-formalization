module

public import QINilpotent.PaperII.Planes.Rotated
public import QINilpotent.PaperII.Orbit.CompactOrbit

/-! Paper II, red:planes. Orthogonal projections onto the orbit planes
are limits of good projections whenever the good rotations are dense. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open Variation MatrixGroup Orbit

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π σ : N →* G} {A B : E →ₗ[ℝ] V} {P Q : G → E} {f : G → N} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace N] [IsIsometricSMul N N] {k l : ℝ≥0}
    {a : E ≃ₗ[ℝ] E} {U : N ≃* N}
    {T : Submodule ℝ E} {J : Subgroup (E ≃ₗ[ℝ] E)}

def rotations (H : Stratified e D i c) (K : Stratified d D' j c') (μ : Measure G)
    (f : G → N) (π : N →* G) (A : E →ₗ[ℝ] V) : Set (E →L[ℝ] E) :=
  {X | ∃ (a : E ≃ₗ[ℝ] E) (U : N ≃* N) (P : G → E) (s : Set G),
    operator a = X ∧ extendsBlock K.horizontal a U ∧ Eligible H K μ (U ∘ f) π A P s}

theorem rotate_available (u : LipschitzWith k f) (z : AntilipschitzWith l f)
    {X : E →L[ℝ] E} (h : X ∈ closure (rotations H K μ f π A)) :
    A.toContinuousLinearMap.comp X ∈ closure (available H K f) := by
  have t : Continuous (fun Y : E →L[ℝ] E => A.toContinuousLinearMap.comp Y) :=
    continuous_const.clm_comp continuous_id
  apply t.closure_preimage_subset
  refine closure_mono ?_ h
  rintro _ ⟨a,U,P,s,rfl,r,h⟩
  exact (h.rotate r).available_of u z

omit [FiniteDimensional ℝ V] in
theorem Projects.rotate (p : Projects A T) (h : operator a ∈ operators (MatrixGroup.K J)) :
    Projects (A.comp a.symm.toLinearMap) (Orbit.push (operator a) T) := by
  have iso (y : E) : ‖a.symm y‖ = ‖y‖ := by
    have u : ‖a (a.symm y)‖ = ‖a.symm y‖ := orthogonal_norm (mem_K.mp h).2 _
    exact u.symm.trans (by rw [a.apply_symm_apply])
  refine ⟨fun y => (p.bound _).trans_eq (iso y),fun y => ?_⟩
  change ‖A (a.symm y)‖ = ‖y‖ ↔ _
  rw [← iso y,p.exact_on]
  constructor
  · exact fun m => ⟨_,m,a.apply_symm_apply y⟩
  · rintro ⟨x,m,rfl⟩
    change a.symm (a x) ∈ T
    rwa [a.symm_apply_apply]

theorem red_planes (u : LipschitzWith k f) (z : AntilipschitzWith l f)
    (p : Projects A T) (dim : finrank ℝ T = finrank ℝ V)
    (h : ∀ᵐ x ∂μ, plane H K f x ∈ orbit (MatrixGroup.K J) T)
    (r : principal (MatrixGroup.K J) ⊆ closure (rotations H K μ f π A)) :
    ∃ S, Parallel H K μ f S := by
  apply parallel u z
  filter_upwards [h] with x hx
  obtain ⟨X,m,t⟩ := hx
  rw [← t]
  have k := principal_sub _ m
  refine ⟨(push_finrank k _).trans dim,?_⟩
  obtain ⟨a,g,rfl⟩ := k
  exact ⟨_,rotate_available u z (r (principal_inv m)),p.rotate (mem_operators.mpr g)⟩

end QINilpotent.PaperII.Planes
