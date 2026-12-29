module

public import QINilpotent.PaperII.IndexedFace.Form

/-! Every indexed subdiagram containing a marked node has this length data. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne
open scoped Submodule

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
variable {ι : Type*}
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀

theorem common_length (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (l : α ∈ active (fullGroup H.horizontal) Y μ)
    (b : β ∈ nodes (fullGroup H.horizontal) Y)
    (m : β ∈ active (fullGroup H.horizontal) Y μ) : factor α = factor β := by
  by_cases n : α = β
  · rw [n]
  obtain ⟨A,k,t,_⟩ := f.exchange r₀ a l b m n
  exact same_length k t

noncomputable def listing (v : ι → T →ₗ[ℝ] ℝ)
    (p : ∀ i, v i ∈ nodes (fullGroup H.horizontal) Y) (l : Function.Injective v)
    (o : ι) (m : v o ∈ active (fullGroup H.horizontal) Y μ) :
    Listing (fullGroup H.horizontal) Y μ ι :=
  ⟨f.toGenerated,v,p,l,o,m,fun j g =>
    ⟨f.mark_one r₀ (p j) g,f.common_length r₀ (p j) g (p o) m⟩⟩

noncomputable def on_set (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (k : α ∈ J) (m : α ∈ active (fullGroup H.horizontal) Y μ) :
    Listing (fullGroup H.horizontal) Y μ J :=
  f.listing r₀ Subtype.val (fun a => j a.property) Subtype.val_injective ⟨α,k⟩ m

theorem on_set_face (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (k : α ∈ J) (m : α ∈ active (fullGroup H.horizontal) Y μ) :
    (f.on_set r₀ j k m).face = piece μ J := by
  change piece μ (Set.range (Subtype.val : J → _)) = _
  rw [Subtype.range_val]

end Frame

end QINilpotent.PaperII.Higher
