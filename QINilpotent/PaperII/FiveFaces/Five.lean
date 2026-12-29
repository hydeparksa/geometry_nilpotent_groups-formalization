module

public import QINilpotent.PaperII.FiveFaces.Triples

/-! Paper II §15, split:five. The five marked faces, their two highest weights and the determined bracket. -/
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
    {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {C : Chain L n} {N : Submodule ℝ L}

open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}


inductive FiveRows (f : Frame (fullGroup H.horizontal) Y μ x) (m : Model H W) : Prop
  | adjoint {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)} (s : Spectrum d m) :
      Row s f.top aTwo ![1,1] ![1,1] (midA 1) (midA 2) 8 8 → FiveRows f m
  | spin {d : Listing (fullGroup H.horizontal) Y μ (Fin 3)} (s : Spectrum d m)
      {α β γ : T →ₗ[ℝ] ℝ} : Chain3 (fullGroup H.horizontal) Y α β γ 1 2 →
      d.root = ![α,β,γ] → Row s f.top bThree ![0,0,1] ![1,0,0] 0 midB 8 7 → FiveRows f m
  | primitive {d : Listing (fullGroup H.horizontal) Y μ (Fin 3)} (s : Spectrum d m)
      {α β γ : T →ₗ[ℝ] ℝ} : Chain3 (fullGroup H.horizontal) Y α β γ 2 1 →
      d.root = ![α,β,γ] → Row s f.top cThree ![0,1,0] ![2,0,0] (midC 1) (midC 2) 14 21 →
      FiveRows f m
  | short {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)} (s : Spectrum d m)
      {α β : T →ₗ[ℝ] ℝ} : TripleEdge (fullGroup H.horizontal) Y α β →
      d.root = ![α,β] → Row s f.top gShort ![1,0] ![1,0] (midS 1) (midS 2) 7 7 → FiveRows f m
  | long {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)} (s : Spectrum d m)
      {α β : T →ₗ[ℝ] ℝ} : TripleEdge (fullGroup H.horizontal) Y α β →
      d.root = ![α,β] → Row s f.top gLong ![0,1] ![0,1] (midL 1) (midL 2) 14 14 → FiveRows f m

namespace Frame
variable (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
include f r₀

theorem split_five (m : Model H W) : FiveRows f m := by
  cases f.five_diagrams r₀ with
  | adjoint u v a b k =>
    obtain ⟨d,_,q⟩ := f.numberedA r₀ u v a b k
    obtain ⟨s⟩ := f.spectrum r₀ d m
    exact .adjoint s (s.caseA f r₀ q)
  | spin l k =>
    obtain ⟨d,r,q⟩ := f.numberedB r₀ l k
    obtain ⟨s⟩ := f.spectrum r₀ d m
    exact .spin s k r (s.caseB f r₀ q)
  | primitive l k =>
    obtain ⟨d,r,q⟩ := f.numberedC r₀ l k
    obtain ⟨s⟩ := f.spectrum r₀ d m
    exact .primitive s k r (s.caseC f r₀ q)
  | short l k =>
    obtain ⟨d,r,q⟩ := f.numberedS r₀ l k
    obtain ⟨s⟩ := f.spectrum r₀ d m
    exact .short s k r (s.caseS f r₀ q (by rw [r,pair_range,k.whole]))
  | long l k =>
    obtain ⟨d,r,q⟩ := f.numberedL r₀ l k
    obtain ⟨s⟩ := f.spectrum r₀ d m
    exact .long s k r (s.caseL f r₀ q (by rw [r,pair_range,k.whole]))

end Frame

end QINilpotent.PaperII.Higher
