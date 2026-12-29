module

public import QINilpotent.PaperII.Higher.Frame
public import QINilpotent.PaperII.Propagation.Support
public import QINilpotent.PaperII.ShortWall.Theorem

/-! Paper II §19. On a marked path the bottom weight has loss twice the path root. The full-support face identity would realise it by a double root. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
    {J : Set (T →ₗ[ℝ] ℝ)} {η : T →ₗ[ℝ] ℝ}
open Edge RankOne


namespace Context
variable (r : Context H vol B)
include r

theorem path_obstruction (p : Path.Marked (fullGroup H.horizontal) Y μ α J η)
    (a : α ∈ active (fullGroup H.horizontal) Y μ) (k : Path.Commutes e i (piece μ {α})) :
    False := by
  obtain ⟨_,u,_,t,_,⟨y,_,b,z⟩,_⟩ := Path.common_path p k r.third
  have w := Wall.wide_of_drop p.toGenerated p.route.nodes (fun _ m _ b h => p.drop m b h)
  have f := ((r.face p.toGenerated p.top_line p.route.nodes ⟨α,p.route.head,a⟩ t).2 w).2
  obtain ⟨x,l,g⟩ := mem_weights.mp p.highest.occurs
  have h := Propagation.full p.route
  obtain ⟨Z,m,v⟩ := f x l g (η+η) (h.add h.mem) y b
  exact u (mem_adjointWeights.mpr ⟨Z,m,fun e => z (by rw [← v,e,zero_apply])⟩)

theorem propagate_lines (p : Generated (fullGroup H.horizontal) Y μ)
    (l : finrank ℝ (hSpace T μ) = 1)
    (m : ∀ α ∈ nodes (fullGroup H.horizontal) Y, α ∈ active (fullGroup H.horizontal) Y μ →
      μ (coroot α) = 1 ∧ multiplicity (fullGroup H.horizontal) α = 1 ∧
        Path.Commutes e i (piece μ {α})) :
    SimpleRoots.Lines (fullGroup H.horizontal) Y := by
  intro β b
  rcases Propagation.one_or_many b with v|v
  · exact v
  obtain ⟨α,a,k,h⟩ := SimpleRoots.linked_active p b
  obtain ⟨J,η,t⟩ := Propagation.route p.toChamber b v h
  have z := line_reduced p.toChamber a.1 (m α a k).2.1
  obtain ⟨γ,u,_,I,ξ,w,only⟩ := Propagation.suffix p.toChamber t z ⟨α,t.head,k⟩
  obtain ⟨label,line,cm⟩ := m γ (w.nodes w.head) u
  have q : Path.Marked (fullGroup H.horizontal) Y μ γ I ξ := ⟨p,w,line,label,only,l⟩
  exact (r.path_obstruction q u cm).elim

end Context

end QINilpotent.PaperII.Short
