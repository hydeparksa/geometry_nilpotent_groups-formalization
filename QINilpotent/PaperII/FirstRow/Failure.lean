module

public import QINilpotent.PaperII.FirstRow.Span
public import QINilpotent.PaperII.Quarter.Conclusion

/-! Apply mult:projection to the face and the chosen first row.
For each nonzero highest vector, failure of the graph kernel test
produces a highest obstruction. -/
@[expose] public section
namespace QINilpotent.PaperII.FirstRow
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Loss FaceOrbit

open NNReal Reduction
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {a : V ≃ₗ[ℝ] V} {k l : ℝ≥0}
variable {J I : Set (T →ₗ[ℝ] ℝ)} {γ ξ η : T →ₗ[ℝ] ℝ}

theorem failure (r : Reduced H vol B) (p : Generated (fullGroup H.horizontal) Y μ)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (t : Graph.Flat e i (piece μ J).subtypeL) (n : 2 ≤ finrank ℝ (piece μ J))
    (w : Wide (fullGroup H.horizontal) Y μ J)
    (o : Outside (fullGroup H.horizontal) Y J Z) (b : β ∈ nodes (fullGroup H.horizontal) Y)
    (v : β ∉ J) (a : Touches (fullGroup H.horizontal) μ J β)
    (m : x ∈ hSpace T μ) (k : x ≠ 0) :
    let d := Loss.quotient p o
    ∃ γ X, Leading d Y (d.label β) x γ X := by
  intro d
  apply leading _ m
  intro h
  have l := Quarter.mult_multiple r p u s
  have z := span p j o l m k h
  have base : d.row 0 = piece μ J := quotient_row p o
  have : Finite (tops (fullGroup H.horizontal) Y (piece μ J)) :=
    (FaceOrbit.finite p j).to_subtype
  have q := FaceOrbit.cover p.toChamber (piece μ J)
  have f := FaceOrbit.separated p j w
  have q' : OrbitForms.Cover (fullGroup H.horizontal) (d.row 0)
      (fun a : tops (fullGroup H.horizontal) Y (piece μ J) => a.val) := by rw [base]; exact q
  have n' : 2 ≤ finrank ℝ (d.row 0) := by rwa [base]
  have t' : Graph.Flat e i (d.row 0).subtypeL := by rwa [base]
  obtain ⟨nz,a,c,ff⟩ := first p o b v a
  obtain ⟨_,basis0,hB⟩ := basis z n'
  refine LinearLaw.mult_projection (b := basis0) r t' n' ?_ q' (d.orthogonal (d.index.mp a.property).1.symm)
    (by rw [c]; exact nz) (charts ff) ?_
  · rw [base]; exact f
  · rw [c]; exact hB

end QINilpotent.PaperII.FirstRow
