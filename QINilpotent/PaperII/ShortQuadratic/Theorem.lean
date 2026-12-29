module

public import QINilpotent.PaperII.ShortQuadratic.Line
public import QINilpotent.PaperII.ShortQuadratic.First

/-! Paper II §23, short:quadratic. Raising the vanishing bracket of the highest line with the sum of squares kills brackets with the full first descendant space. -/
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
    {a : V ≃ₗ[ℝ] V} {A B : L →L[ℝ] L} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {ρ : Rep (fullGroup H.horizontal) W}
    {z : W}
    {C : Chain L n}
    {f : Alt U (Chain L n) k} {g : Alt U (Chain L (n+1)) k}



theorem quadratic (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) (h : 2 < μ (coroot α))
    (X : V →L[ℝ] V) (m : X ∈ rootSpace (fullGroup H.horizontal) T (-α)) :
    e.ad (i x) (i (X x)) = 0 := by
  obtain ⟨d⟩ := parameters p.toChamber s
  obtain ⟨Z,hZ⟩ := Quadratic.onto d h ⟨X,m⟩
  have a := Path.derivative (H := H) (adj_alg p.closed p.polar Z.property.1)
    (Quadratic.zero d p bad h)
  rw [Wall.raise_zero p.toChamber p.highest d.pos.1 Z.property p.top,map_zero,map_zero,
    zero_apply,zero_add,Quadratic.raise d p,hZ] at a
  exact a

theorem short_quadratic (p : Summit (fullGroup H.horizontal) Y μ x)
    (s : nodes (fullGroup H.horizontal) Y = {α})
    (bad : ¬ positiveTest H (fullGroup H.horizontal)) (h : 2 < μ (coroot α)) :
    SymbolLoss.Quadratic H Y μ := by
  apply quadratic_of_first p
  intro γ g
  rw [s,Set.mem_singleton_iff] at g
  rw [g]
  exact quadratic p s bad h

end QINilpotent.PaperII.Short
