module

public import QINilpotent.PaperII.MarkPair.Exchange

/-! The diagram is connected and has one mark or two neighbouring marks. -/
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
namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    [facts : WallFacts r₀]
include f r₀

open Propagation

theorem path_from_mark (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (l : α ∈ active (fullGroup H.horizontal) Y μ) (b : β ∈ nodes (fullGroup H.horizontal) Y) :
    Linked (fullGroup H.horizontal) Y α β := by
  obtain ⟨γ,c,k,t⟩ := linked_active f.toGenerated b
  by_cases v : α = γ
  · exact v.symm ▸ t
  exact Relation.ReflTransGen.head ⟨a,c,f.adjacent r₀ a l c k v⟩ t

omit f r₀ [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem reverse_path (t : Linked M Y α β) : Linked M Y β α := by
  induction t with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.2.1,h.1,by rw [sharp_symm]; exact h.2.2⟩ ih

theorem connected (a : α ∈ nodes (fullGroup H.horizontal) Y)
    (b : β ∈ nodes (fullGroup H.horizontal) Y) : Linked (fullGroup H.horizontal) Y α β := by
  obtain ⟨γ,c,k⟩ := f.marked
  exact Relation.ReflTransGen.trans (reverse_path (f.path_from_mark r₀ c k a))
    (f.path_from_mark r₀ c k b)

theorem neighbour (a : α ∈ nodes (fullGroup H.horizontal) Y) :
    ∃ β ∈ nodes (fullGroup H.horizontal) Y, α (sharp T β) < 0 := by
  obtain ⟨β,b,n⟩ := f.plural.exists_ne α
  have t := f.connected r₀ b a
  cases t with
  | refl => exact (n rfl).elim
  | tail _ w => exact ⟨_,w.1,by rw [sharp_symm]; exact w.2.2⟩

end Frame

end QINilpotent.PaperII.Higher
