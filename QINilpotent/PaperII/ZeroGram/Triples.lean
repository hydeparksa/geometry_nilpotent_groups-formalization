module

public import QINilpotent.PaperII.ZeroGram.Planes

/-! The actual dimensions and weight multiplicities for the two marked rank-three diagrams. -/
@[expose] public section
namespace QINilpotent.PaperII.Higher
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open FaceOrbit Edge SimpleRoots RankOne LastLowering
open scoped Submodule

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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 3)}
    {a₀ : Option (Fin 3) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 3)} {a b : Option (Fin 3) → ℤ} {o l : (Fin 3)} {z w : W} {P : Submodule ℝ W}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem rowB1 (q : d.matrix = bThree) :
    finrank ℝ (stratum e (i.comp d.face.subtype) 0) = 8 ∧
    ∀ a ∈ spin, s₀.present a ∧ Serre.RealDegree d.matrix a := by
  have s : Support bThree s₀.present := q ▸ s₀.support
  have g : ∀ a ∈ spin, s₀.present a ∧ Serre.RealDegree d.matrix a := by
    intro a t
    have u := firstB s s₀.origin a t
    exact ⟨u,by rw [q]; exact realSpin s u⟩
  refine ⟨?_,g⟩
  rw [s₀.dimension_on_face,s₀.count_subset (F := spin) (by decide)
    (fun a h m => (allowedSpin s m).resolve_right (by omega)) g]
  decide

theorem stopB (q : d.matrix = bThree) (k : 2 ≤ n) : s₀.level n = ⊥ := by
  have s : Support bThree s₀.present := q ▸ s₀.support
  by_contra v
  obtain ⟨a,u,t⟩ := s₀.nonzero_level v
  have w := heightSpin a (bThreeScale.bound (s.occurs t) bThreeBound (by decide))
  omega

theorem rowB2 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = bThree)
    (b : s₀.level 1 ≠ ⊥) :
    s₀.Contents 1 midB vecB 1 7 := by
  have s : Support bThree s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present midB vecB := by
    rw [q]
    exact ⟨by decide,zeroB,s₀.secondB f q b,
      fun _ h => allowedB s h,fun _ h _ => realB s h⟩
  have t : s₀.Detected midB := s₀.detected_second f (by decide) (by rw [q]; exact oppositeB)
  exact s₀.contents p neighbours_vecB t (by decide) (by decide) (by decide) (by decide)

theorem rowC1 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree) :
    s₀.Contents 0 (midC 1) shortC 2 14 := by
  have s : Support cThree s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midC 1) shortC := by
    rw [q]
    exact ⟨by decide,(zeroC 1),firstC s s₀.origin,
      fun _ h => onlyShortC s h (by decide),fun _ h v => realC s h v⟩
  have t : s₀.Detected (midC 1) := s₀.detected_first f (by decide) (by decide)
  exact s₀.contents p neighbours_shortC t (by decide) (by decide) (by decide) (by decide)

theorem rowC2 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (b : s₀.level 1 ≠ ⊥) :
    s₀.Contents 1 (midC 2) rootsC 3 21 := by
  have s : Support cThree s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midC 2) rootsC := by
    rw [q]
    exact ⟨by decide,(zeroC 2),s₀.secondC f q b,
      fun _ h => allowedC s h,fun _ h v => realC s h v⟩
  have t : s₀.Detected (midC 2) := s₀.detected_second f (by decide) (by rw [q]; exact oppositeC)
  exact s₀.contents p neighbours_rootsC t (by decide) (by decide) (by decide) (by decide)

theorem rowC3 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (b : s₀.level 1 ≠ ⊥) (v : s₀.level 2 ≠ ⊥) :
    s₀.Contents 2 (midC 3) shortC 2 14 := by
  have s : Support cThree s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midC 3) shortC := by
    rw [q]
    exact ⟨by decide,(zeroC 3),s₀.thirdC f q b v,
      fun _ h => onlyShortC s h (by decide),fun _ h v => realC s h v⟩
  have t : s₀.Detected (midC 3) := s₀.detected_thirdC f q b
  exact s₀.contents p neighbours_shortC t (by decide) (by decide) (by decide) (by decide)

end Spectrum

end QINilpotent.PaperII.Higher
