module

public import QINilpotent.PaperII.Propagation.Support
public import QINilpotent.PaperII.WallLine.Conclusion

/-! Paper II §11, mult:path. A path from a proper active
reduced node to a multiple node gives a commuting face. Its path
sum violates the full-support bound. -/
@[expose] public section
namespace QINilpotent.PaperII.Propagation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Edge QINilpotent.PaperII.Path
open NormedSpace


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

theorem obstruction (r : Reduction.Reduced H vol B) (p : Marked (fullGroup H.horizontal) Y μ α J η)
    (u : TopWeight Y μ) (s : Separates Y (hWeights T))
    (v : α ∈ active (fullGroup H.horizontal) Y μ)
    (w : Commutes e i (piece μ {α})) : False := by
  obtain ⟨root,_,len,_,cm,_⟩ := common_path p w r.third
  have wide := Wall.wide_of_drop p.toGenerated p.route.nodes
    (fun _ m _ b h => p.drop m b h)
  have size := Wall.dimension p.toGenerated v p.route.head
  have k := Wall.mult_wall r p.toGenerated u s p.route.nodes cm size wide
  have h := k.short _ root (full p.route)
  linarith [sharp_pos (ne_of_positive root)]

/-- In a reduced counterexample, the component of a proper active
reduced wall has only simple root spaces of dimension one. -/
theorem mult_path (r : Reduction.Reduced H vol B)
    (p : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ)
    (s : Separates Y (hWeights T)) (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (v : α ∈ active (fullGroup H.horizontal) Y μ)
    (h : Strings.Reduced (fullGroup H.horizontal) α) (q : piece μ {α} ≠ ⊤)
    (b : β ∈ nodes (fullGroup H.horizontal) Y) (e : Linked (fullGroup H.horizontal) Y α β) :
    multiplicity (fullGroup H.horizontal) β = 1 := by
  rcases one_or_many b with l|m
  · exact l
  obtain ⟨J,η,t⟩ := route p.toChamber b m e
  obtain ⟨γ,k,z,I,ξ,w,only⟩ := suffix p.toChamber t h ⟨α,t.head,v⟩
  have n := w.nodes w.head
  obtain ⟨l,g,cm,_⟩ := WallLine.mult_proper r p u s n k z (all_proper p a v q n)
  have mark : Marked (fullGroup H.horizontal) Y μ γ I ξ :=
    ⟨p,w,l,g,only,Quarter.mult_multiple r p u s⟩
  exact (obstruction r mark u s k cm).elim

end QINilpotent.PaperII.Propagation
