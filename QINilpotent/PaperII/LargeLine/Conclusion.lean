module

public import QINilpotent.PaperII.PlaneRigidity.Affine

/-! Paper II, split:enlarged. The proof uses the larger commuting subspace for every highest value above four. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {p : Fin s → L} {w : Fin s → ℝ} {N : Submodule ℝ L}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n} {l m : ℕ} {a₁ a₂ a₃ : U}
    {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}
    {F₁ F₂ F₃ : U →ₗ[ℝ] L} {z₁ z₂ z₃ : L} {ξ η ζ : L →L[ℝ] ℝ}

open MeasureTheory Measure
variable [FiniteDimensional ℝ U] [MeasurableSpace G] [BorelSpace G] (vol : Measure G)
    [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include d h vol

theorem split_enlarged (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) (p : 4 < μ (coroot α))
    (a : 1 < finrank ℝ U) : globalAffinity D := by
  by_cases t : positiveTest H (fullGroup H.horizontal)
  · exact global_of_tests vol d.polar hi nz (.inr t)
  let b := stdOrthonormalBasis ℝ U
  have r : 2 < μ (coroot α) := by linarith
  have s : Graph.Simple (fullGroup H.horizontal) ⊤ := by
    rw [← h.spans]
    exact Span.simple d.toChamber h.line
  exact (d.enlarged_chart h r a b).affine (d.enlarged_flat h b p t) (d.axes_span h b r)
    (d.enlarged_dim h r b) vol s (d.enlarged_proper h r a b)
    (fun _ m => d.principal_enlarged h b (mem_operators.mpr m))

end Data

end QINilpotent.PaperII.RankOne
