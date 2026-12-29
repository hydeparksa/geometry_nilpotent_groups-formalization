module

public import QINilpotent.PaperII.ShortFixed.Line
public import QINilpotent.PaperII.ShortFixed.Signs

/-! Paper II §23, short:euler. The test applies both to reduced rank one and when twice the simple restricted root also occurs. The proof uses the cochain differential and a triangular contraction. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open RankOne.Data (label)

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
    {C : Chain L n}
    {m l : ℕ} {ξ : L →L[ℝ] ℝ}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}

open WallVolume WallSpectrum

theorem fixed_test (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α}) (even : Even (j+1))
    (w : u ∈ stratum e i j) (n : u ≠ 0) (eig : axis H α u = Real.exp t • u) (ht : 0 < t)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨d⟩ := parameters p.toChamber s
  exact d.line_test p.toGenerated (d.based_line p even w n eig b) ht (Nat.succ_pos _)

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] (vol : Measure G) [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]

include vol in
theorem short_euler (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (hi : Adapted.Irreducible (fullGroup H.horizontal)) (nz : ∃ x y z, H.tensor.T x y z ≠ 0)
    (even : Even (j+1)) (w : u ∈ stratum e i j) (n : u ≠ 0)
    (eig : axis H α u = Real.exp t • u) (ht : 0 < t)
    (b : ∀ X, Based (fullGroup H.horizontal) Y μ α X → extend H X u = u) :
    globalAffinity D :=
  global_of_tests vol p.polar hi nz (.inr (fixed_test p s even w n eig ht b))

end QINilpotent.PaperII.Short
