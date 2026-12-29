module

public import QINilpotent.PaperII.LightChanges.Positive

/-! Paper II §14, split:q2 and split:quartic. Both assertions use the same test, in the first omitted degree. -/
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

namespace Data
variable (d : Data (fullGroup H.horizontal) Y α U)
    (h : Summit (fullGroup H.horizontal) Y μ x)

include d h
theorem two_test [FiniteDimensional ℝ U] (q : μ (coroot α) = 2)
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) :=
  (LightFrame.coordinates (stdOrthonormalBasis ℝ U) d.parameter).vector_positive d h q nz

theorem quartic_test [FiniteDimensional ℝ U] (q : μ (coroot α) = 4) (z : d.column x 1 = 0)
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) :=
  (LightFrame.coordinates (stdOrthonormalBasis ℝ U) d.parameter).quartic_positive d h q z nz

open MeasureTheory Measure
variable [FiniteDimensional ℝ U] [MeasurableSpace G] [BorelSpace G] (vol : Measure G)
    [IsHaarMeasure vol] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
include vol

theorem split_q2 (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) (q : μ (coroot α) = 2) :
    globalAffinity D :=
  global_of_tests vol d.polar hi nz (.inr (d.two_test h q nz))

theorem split_quartic (hi : Adapted.Irreducible (fullGroup H.horizontal))
    (nz : ∃ a b c, H.tensor.T a b c ≠ 0) (q : μ (coroot α) = 4)
    (z : ∀ u, e.ad (i x) (i (d.lower u x)) = 0) :
    globalAffinity D :=
  global_of_tests vol d.polar hi nz (.inr (d.quartic_test h q (LinearMap.ext z) nz))

end Data

end QINilpotent.PaperII.RankOne
