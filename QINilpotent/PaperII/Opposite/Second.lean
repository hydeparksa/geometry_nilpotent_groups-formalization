module

public import QINilpotent.PaperII.Opposite.Third

/-! A non-zero bracket forces the complete non-zero weight table in degree two. -/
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

theorem secondA (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = aTwo)
    (h : s₀.level 1 ≠ ⊥) : Full s₀.present (midA 2) rootsA :=
  fullA (q ▸ s₀.support) (s₀.noncentral
    (s₀.detected_second f (a := (midA 2)) (by decide) (by rw [q]; exact oppositeA))
    (n := 1) (by decide) h)

theorem secondS (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gShort)
    (h : s₀.level 1 ≠ ⊥) : Full s₀.present (midS 2) shortG :=
  fullShortS (q ▸ s₀.support) (s₀.noncentral
    (s₀.detected_second f (a := (midS 2)) (by decide) (by rw [q]; exact oppositeS))
    (n := 1) (by decide) h)

theorem secondL (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = gLong)
    (h : s₀.level 1 ≠ ⊥) : Full s₀.present (midL 2) rootsG :=
  fullL (q ▸ s₀.support) (s₀.noncentral
    (s₀.detected_second f (a := (midL 2)) (by decide) (by rw [q]; exact oppositeL))
    (n := 1) (by decide) h)

end Spectrum

namespace Spectrum
variable {d' : Listing (fullGroup H.horizontal) Y μ (Fin 3)} (s₀ : Spectrum d' m)
include s₀

theorem secondB (f : Frame (fullGroup H.horizontal) Y μ x) (q : d'.matrix = bThree)
    (h : s₀.level 1 ≠ ⊥) : Full s₀.present midB vecB :=
  fullB (q ▸ s₀.support) (s₀.noncentral
    (s₀.detected_second f (a := midB) (by decide) (by rw [q]; exact oppositeB))
    (n := 1) (by decide) h)

end Spectrum

end QINilpotent.PaperII.Higher
