module

public import QINilpotent.PaperII.ShortOdd.Data
public import QINilpotent.PaperII.ShortVector.Small

/-! For coroot value four, the symmetric target rules out the simultaneous vanishing of the positive test and the descended quadratic relations. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering RankOne
open WallVolume WallSpectrum

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B : L →L[ℝ] L} {n j k : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {a₁ : U} {q : ℕ}


theorem four_test (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (r : Strings.Reduced (fullGroup H.horizontal) α)
    (w : μ (coroot α) = 4) (q : SymbolLoss.Descent.{0} H Y μ) :
    positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨d⟩ := reduced_data p.toChamber s r
  let v := LightFrame.coordinates (stdOrthonormalBasis ℝ _) d.parameter
  by_contra n
  exact symmetric_forbidden v d p q w (short_quadratic p s n (by linarith))

theorem two_cubic [FiniteDimensional ℝ U] (d : Data (fullGroup H.horizontal) Y α U)
    (p : Summit (fullGroup H.horizontal) Y μ x) (w : μ (coroot α) = 2)
    (n : ¬ positiveTest H (fullGroup H.horizontal)) : SymbolLoss.Cubic H Y μ := by
  have v : d.column x 2 = 0 := by
    by_contra z
    exact n (d.longer p le_rfl z (by norm_num [w]))
  apply cubic_of_first p
  intro γ a X b
  obtain ⟨u,rfl⟩ := PairModel.lowerings d a b
  exact LinearMap.congr_fun v u

end QINilpotent.PaperII.Short
