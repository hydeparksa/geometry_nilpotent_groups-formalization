module

public import QINilpotent.PaperII.FiveFaces.Three

/-! Indexing the two-node faces, with both choices of the marking on the triple edge. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule
open Table

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
include f r₀

theorem numberedA (u : α ∈ nodes (fullGroup H.horizontal) Y)
    (v : β ∈ nodes (fullGroup H.horizontal) Y) (a : α ∈ active (fullGroup H.horizontal) Y μ)
    (b : β ∈ active (fullGroup H.horizontal) Y μ) (k : Bond α β 1 1) :
    ∃ d : Listing (fullGroup H.horizontal) Y μ (Fin 2), d.root = ![α,β] ∧ d.matrix = aTwo := by
  have n := distinct u.1 (k.negative one_pos (ne_of_positive u.1))
  let d := f.listing r₀ ![α,β] (by intro i; fin_cases i <;> simp [u,v]) (pair_inj n) 0 a
  refine ⟨d,rfl,Listing.datum_eq ?_⟩
  exact d.pair_matrix (m := 1) (n := 1) rfl k
    (by simpa using f.mark_one r₀ u a) (by simpa using f.mark_one r₀ v b)

theorem numberedS (s : Sole (fullGroup H.horizontal) Y μ α)
    (k : TripleEdge (fullGroup H.horizontal) Y α β) :
    ∃ d : Listing (fullGroup H.horizontal) Y μ (Fin 2), d.root = ![α,β] ∧ d.matrix = gShort := by
  let d := f.listing r₀ ![α,β] (by intro i; fin_cases i <;> simp [k.short,k.long])
    (pair_inj k.ne) 0 s.marked
  refine ⟨d,rfl,Listing.datum_eq ?_⟩
  exact d.pair_matrix (m := 1) (n := 0) rfl k.bond
    (by simpa using s.value) (by simpa using s.inactive k.long k.ne.symm)

theorem numberedL (s : Sole (fullGroup H.horizontal) Y μ β)
    (k : TripleEdge (fullGroup H.horizontal) Y α β) :
    ∃ d : Listing (fullGroup H.horizontal) Y μ (Fin 2), d.root = ![α,β] ∧ d.matrix = gLong := by
  let d := f.listing r₀ ![α,β] (by intro i; fin_cases i <;> simp [k.short,k.long])
    (pair_inj k.ne) 1 s.marked
  refine ⟨d,rfl,Listing.datum_eq ?_⟩
  exact d.pair_matrix (m := 0) (n := 1) rfl k.bond
    (by simpa using s.inactive k.short k.ne) (by simpa using s.value)

end Frame

end QINilpotent.PaperII.Higher
