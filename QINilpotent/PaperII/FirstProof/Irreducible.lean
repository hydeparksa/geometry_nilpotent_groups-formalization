module

public import QINilpotent.PaperII.FirstProof.Global

/-! Paper II, split:final. The global form uses the first route just completed. For the identity component the first kernel is automatically zero in step at least three. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstProof
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Higher

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}

theorem full_of_simple (s : Graph.Simple M ⊤) : Adapted.Irreducible M := by
  intro E stable
  by_cases t : E = ⊥
  · exact .inl t
  obtain ⟨x,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot t
  refine .inr (top_unique ((s.generates x Submodule.mem_top n).trans (cyclic_le ?_)))
  intro A hA y hy
  obtain ⟨a,m,rfl⟩ := principal_sub M hA
  have k : y ∈ E := (Submodule.span_singleton_le_iff_mem _ _).mpr h hy
  exact (stable a m).le (show a y ∈ E.map a.toLinearMap from ⟨y,k,rfl⟩)

theorem split_final [IsIsometricSMul G G] (s : Graph.Simple (fullGroup H.horizontal) ⊤)
    (third : ∃ x y z, H.tensor.T x y z ≠ 0) : globalAffinity D :=
  affinity H (Coercivity.first_zero H (full_of_simple s) third)

end QINilpotent.PaperII.FirstProof
