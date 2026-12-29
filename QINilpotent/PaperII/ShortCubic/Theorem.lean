module

public import QINilpotent.PaperII.ShortCubic.Full
public import QINilpotent.PaperII.ShortOdd.Theorem

/-! Paper II §23, the small reduced strings. The cubic criterion disposes of coroot value two. The remaining reduced strings have even value at least six. -/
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


theorem two_test (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (r : Strings.Reduced (fullGroup H.horizontal) α)
    (w : μ (coroot α) = 2) (q : SymbolLoss.Descent.{0} H Y μ)
    (n : ∃ a b c, H.tensor.T a b c ≠ 0) : positiveTest H (fullGroup H.horizontal) := by
  obtain ⟨d⟩ := reduced_data p.toChamber s r
  let v := LightFrame.coordinates (stdOrthonormalBasis ℝ _) d.parameter
  by_contra b
  exact vector_forbidden v d p q w (Vector.full v d p w n) (two_cubic d p w b)

theorem large_even (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (r : Strings.Reduced (fullGroup H.horizontal) α)
    (q : SymbolLoss.Descent.{0} H Y μ) (f : H.tensor.first = ⊥)
    (n : ∃ a b c, H.tensor.T a b c ≠ 0) (bad : ¬ positiveTest H (fullGroup H.horizontal)) :
    ∃ d : ℕ, 3 ≤ d ∧ μ (coroot α) = 2 * d := by
  obtain ⟨d⟩ := reduced_data p.toChamber s r
  obtain ⟨k,w⟩ := p.mark d.pos
  have t := d.mark_positive p
  have o : Even k := Nat.not_odd_iff_even.mp (fun o => bad (odd_test p s r w o f))
  obtain ⟨j,rfl⟩ := o
  have v : μ (coroot α) = 2 * j := by rw [w,Nat.cast_add]; ring
  refine ⟨j,?_,v⟩
  have a : j ≠ 0 := by intro e; rw [e,Nat.cast_zero] at v; linarith
  have b : j ≠ 1 := by intro e; exact bad (two_test p s r (by norm_num [v,e]) q n)
  have c : j ≠ 2 := by intro e; exact bad (four_test p s r (by norm_num [v,e]) q)
  omega

end QINilpotent.PaperII.Short
