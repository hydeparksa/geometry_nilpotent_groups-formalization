module

public import QINilpotent.PaperII.ZeroGram.Contents

/-! The actual dimensions and weight multiplicities for the three marked rank-two diagrams. -/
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
    {d : Listing (fullGroup H.horizontal) Y μ (Fin 2)}
    {a₀ : Option (Fin 2) → ℤ} {m : Model H W}
    {r₁ r₂ : List (Fin 2)} {a b : Option (Fin 2) → ℤ} {o l : (Fin 2)} {z w : W} {P : Submodule ℝ W}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem rowA1 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = aTwo) :
    s₀.Contents 0 (midA 1) rootsA 2 8 := by
  have s : Support aTwo s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midA 1) rootsA := by
    rw [q]
    exact ⟨by decide,(zeroA 1),firstA s s₀.origin,
      fun _ h => allowedA s h,fun _ h v => realA s h v⟩
  have t : s₀.Detected (midA 1) := s₀.detected_first f (by decide) (by decide)
  exact s₀.contents p neighbours_rootsA t (by decide) (by decide) (by decide) (by decide)

theorem rowA2 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = aTwo)
    (b : s₀.level 1 ≠ ⊥) :
    s₀.Contents 1 (midA 2) rootsA 2 8 := by
  have s : Support aTwo s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midA 2) rootsA := by
    rw [q]
    exact ⟨by decide,(zeroA 2),s₀.secondA f q b,
      fun _ h => allowedA s h,fun _ h v => realA s h v⟩
  have t : s₀.Detected (midA 2) := s₀.detected_second f (by decide) (by rw [q]; exact oppositeA)
  exact s₀.contents p neighbours_rootsA t (by decide) (by decide) (by decide) (by decide)

theorem rowS1 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gShort) :
    s₀.Contents 0 (midS 1) shortG 1 7 := by
  have s : Support gShort s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midS 1) shortG := by
    rw [q]
    exact ⟨by decide,(zeroS 1),firstS s s₀.origin,
      fun _ h => onlyShortG s h (by decide),fun _ h v => realS s h v⟩
  have t : s₀.Detected (midS 1) := s₀.detected_first f (by decide) (by decide)
  exact s₀.contents p neighbours_shortG t (by decide) (by decide) (by decide) (by decide)

theorem rowS2 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gShort)
    (b : s₀.level 1 ≠ ⊥) :
    s₀.Contents 1 (midS 2) shortG 1 7 := by
  have s : Support gShort s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midS 2) shortG := by
    rw [q]
    exact ⟨by decide,(zeroS 2),s₀.secondS f q b,
      fun _ h => onlyShortG s h (by decide),fun _ h v => realS s h v⟩
  have t : s₀.Detected (midS 2) := s₀.detected_second f (by decide) (by rw [q]; exact oppositeS)
  exact s₀.contents p neighbours_shortG t (by decide) (by decide) (by decide) (by decide)

theorem rowL1 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gLong) :
    s₀.Contents 0 (midL 1) rootsG 2 14 := by
  have s : Support gLong s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midL 1) rootsG := by
    rw [q]
    exact ⟨by decide,(zeroL 1),firstL s s₀.origin,
      fun _ h => allowedL s h,fun _ h v => realL s h v⟩
  have t : s₀.Detected (midL 1) := s₀.detected_first f (by decide) (by decide)
  exact s₀.contents p neighbours_rootsG t (by decide) (by decide) (by decide) (by decide)

theorem rowL2 (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gLong)
    (b : s₀.level 1 ≠ ⊥) :
    s₀.Contents 1 (midL 2) rootsG 2 14 := by
  have s : Support gLong s₀.present := q ▸ s₀.support
  have p : Profile d.matrix s₀.present (midL 2) rootsG := by
    rw [q]
    exact ⟨by decide,(zeroL 2),s₀.secondL f q b,
      fun _ h => allowedL s h,fun _ h v => realL s h v⟩
  have t : s₀.Detected (midL 2) := s₀.detected_second f (by decide) (by rw [q]; exact oppositeL)
  exact s₀.contents p neighbours_rootsG t (by decide) (by decide) (by decide) (by decide)

end Spectrum

end QINilpotent.PaperII.Higher
