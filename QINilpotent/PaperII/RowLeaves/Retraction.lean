module

public import QINilpotent.PaperII.Generic.Rotations
public import QINilpotent.PaperII.Retract.Splitting

/-! The limit of the graded automorphisms defining an exposed face
gives a homomorphism to the leaf, with exactly the prescribed
horizontal projection. -/
@[expose] public section
namespace QINilpotent.PaperII.RowLeaves
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow
open QINilpotent.PaperII.Planes Variation MatrixGroup Orbit RowCriterion Retract Adapted Roots

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}

theorem retraction (m : E.starProjection ∈ closure (operators (fullGroup H.horizontal))) :
    ∃ π : G →* H.horizontal.H E,
      Flow.Graded (H.leafChart E) (leafIncl e i E) e i π E.orthogonalProjectionOnto.toLinearMap := by
  let A := Retract.extend H E.starProjection
  have t := extend_lift H m
  let P : G →* G :=
    { toFun := fun g => e.exp (A (e.exp.symm g))
      map_one' := by simp [← e.zero]
      map_mul' := by
        intro g h
        obtain ⟨x,rfl⟩ := e.exp.surjective g
        obtain ⟨y,rfl⟩ := e.exp.surjective h
        simp only [e.exp.symm_apply_apply]
        change e.exp (A (e.product (x,y))) = _
        rw [Variation.integrate H (A := A) (t.bracket H), ExpChart.product, e.exp.apply_symm_apply] }
  have in_leaf (x : G) : P x ∈ H.horizontal.H E :=
    (H.matches_leaf E _).mpr (lands H t E.starProjection_apply_mem _)
  refine ⟨P.codRestrict _ in_leaf,⟨?_,?_⟩⟩
  · exact (e.exp.continuous.comp (A.continuous.comp e.exp.symm.continuous)).subtype_mk _
  · intro v
    apply Subtype.ext
    change e.exp (A (e.exp.symm (e.exp (i v)))) = e.exp (i (E.starProjection v))
    rw [e.exp.symm_apply_apply]
    exact congrArg e.exp (t.first v)

end QINilpotent.PaperII.RowLeaves
