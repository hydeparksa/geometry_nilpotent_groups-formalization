module

public import QINilpotent.PaperII.Opposite.Raised

/-! The third layer in the primitive row has no trivial summand and, if non-zero, contains the full short orbit. -/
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

theorem secondC (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (h : s₀.level 1 ≠ ⊥) : Full s₀.present (midC 2) rootsC :=
  fullC (q ▸ s₀.support) (s₀.noncentral
    (s₀.detected_second f (midC_none 2) (by rw [q]; exact oppositeC)) (n := 1) (midC_none 2) h)

theorem detected_thirdC (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (h : s₀.level 1 ≠ ⊥) : s₀.Detected (midC 3) := by
  have t := s₀.secondC f q h ![-2,-2,-1] (by decide)
  have k : 0 < Serre.mark d.matrix (some 0) (offset (midC 2) ![-2,-2,-1]) := by rw [q]; decide
  refine s₀.detected_raised f (n := 1) (midC_none 3) (by rw [q]; exact zeroC 3)
    t k (by decide) ?_
  have l := s₀.support.up t k
  rw [show offset (midC 2) ![-2,-2,-1] - Serre.unit (some 0) =
    offset (midC 2) ![-1,-2,-1] by decide] at l
  rw [q,show midC 3 - Serre.unit none = offset (midC 2) ![-1,-2,-1] by decide]
  exact realC (q ▸ s₀.support) l (by decide)

theorem thirdC (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = cThree)
    (h : s₀.level 1 ≠ ⊥) (v : s₀.level 2 ≠ ⊥) : Full s₀.present (midC 3) shortC :=
  fullShortC (q ▸ s₀.support)
    (s₀.noncentral (s₀.detected_thirdC f q h) (n := 2) (midC_none 3) v)

end Spectrum

end QINilpotent.PaperII.Higher
