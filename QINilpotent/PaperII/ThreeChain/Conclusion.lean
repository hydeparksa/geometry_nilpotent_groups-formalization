module

public import QINilpotent.PaperII.ThreeChain.Last

/-! Paper II §14, split:chain. The ordinary coroot inequality and the exceptional step-three case. -/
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

include vol h in
theorem split_chain (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (p : 2 ≤ m) (last : d.column x m ≠ 0) (r : d.column x (m+1) = 0)
    (t : 2 < m * μ (coroot α) ∨ (c = 3 ∧ m = 2 ∧ μ (coroot α) = 1)) :
    globalAffinity D :=
  global_of_tests vol d.polar hi nz (.inr (d.last_test h p last r t))

end Data

end QINilpotent.PaperII.RankOne
