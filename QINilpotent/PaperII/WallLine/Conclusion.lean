module

public import QINilpotent.PaperII.WallLine.Fixed
public import QINilpotent.PaperII.WallLine.Smallest

/-! Paper II §11, mult:proper. Apply the fixed-vector Euler
criterion to the full compact stabiliser, then the positive test
for a minimal exposed face. -/
@[expose] public section
namespace QINilpotent.PaperII.WallLine
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open FaceOrbit Wall Envelope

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

theorem Data.commutes (d : Data (fullGroup H.horizontal) Y μ α) (r : Reduction.Reduced H vol B)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (q : piece μ {α} ≠ ⊤) : Path.Commutes e i (piece μ {α}) := by
  by_contra n
  let M := fullGroup H.horizontal
  let S := {ν | Highest M Y ν ∧ hSpace T ν ∈ tops M Y (hSpace T μ)}
  obtain ⟨_,hf,hi⟩ := r.normal.bilip
  have irr := r.irreducible.full H hf hi
  have f : Span.Family M Y μ S := ⟨d.toChamber,irr,u,s,r.noncompact,fun _ => Iff.rfl⟩
  obtain ⟨Z,t⟩ := outside d.toChamber d.single
  have exp := d.exposes t
  obtain ⟨ν,m,k⟩ := d.missing q
  obtain ⟨U,z,p⟩ := positive_face d.toChamber (f.scalar r.normal r.irreducible)
    exp (d.first _) m k
  have v := Face.leaf_euler_of_fixed H (closed_full H) le_rfl (E := piece μ {α})
    (fun l => d.fixed n ⟨_,l.property,rfl⟩)
  have w := Face.class_test r.polar d.torus exp d.smallest v z p
  exact CompactCase.failure r.normal (Coercivity.global_of_tests vol r.polar irr r.third (.inr w))

theorem mult_proper (r : Reduction.Reduced H vol B)
    (g : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ)
    (s : Separates Y (hWeights T)) (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (v : α ∈ active (fullGroup H.horizontal) Y μ)
    (h : Strings.Reduced (fullGroup H.horizontal) α) (q : piece μ {α} ≠ ⊤) :
    Edge.multiplicity (fullGroup H.horizontal) α = 1 ∧ μ (coroot α) = 1 ∧
    Path.Commutes e i (piece μ {α}) ∧
    ∀ β ∈ nodes (fullGroup H.horizontal) Y, β ∈ active (fullGroup H.horizontal) Y μ →
      β ≠ α → ∃ A, ∃ k : A ∈ operators (Mstar (fullGroup H.horizontal) Y),
        (mem_Mstar.mp k).1.twist α ≠ α := by
  have d : Data (fullGroup H.horizontal) Y μ α := ⟨g,Quarter.mult_multiple r g u s,a,v,h⟩
  have t := d.commutes r u s q
  have e := Wall.one r g u s a v t
  refine ⟨d.multiplicity e,e,t,?_⟩
  intro β b w k
  by_contra! fixed
  have z := Wall.mult_wall r g u s d.single t (Wall.dimension g v (mem_singleton α))
    (wide_fixed fixed)
  exact k (mem_singleton_iff.mp (z.internal α (mem_singleton α) v β b w))

end QINilpotent.PaperII.WallLine
