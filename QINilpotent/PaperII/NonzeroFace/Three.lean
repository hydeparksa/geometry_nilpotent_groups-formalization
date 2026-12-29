module

public import QINilpotent.PaperII.NonzeroFace.Adjoint

/-! In rank three the reflected loss would be twice a root or a sum of orthogonal simple roots. -/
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
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem nonzeroB (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = bThree) : s₀.level 1 ≠ ⊥ := by
  intro t
  have w := firstB (show Support bThree s₀.present from q ▸ s₀.support) s₀.origin
  have a := w (tuple 1 ![1,2,3]) (by decide)
  have b := w (tuple 1 ![1,2,2]) (by decide)
  have h0 := s₀.forced_root f r₀ t a b (by decide) (by decide) (by decide)
  have h1 := d.reflect_hit h0 2
  rw [q,show Serre.reflect bThree (some 2) (tuple 0 ![1,2,3]) =
    tuple 0 ![1,2,1] by decide] at h1
  have h2 := d.reflect_hit h1 1
  rw [q,show Serre.reflect bThree (some 1) (tuple 0 ![1,2,1]) =
    Serre.unit (some 0) + Serre.unit (some 2) by decide] at h2
  exact d.impossible f (.inr (by rw [q]; decide)) h2

theorem nonzeroC (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = cThree) : s₀.level 1 ≠ ⊥ := by
  intro t
  have w := firstC (show Support cThree s₀.present from q ▸ s₀.support) s₀.origin
  have a := w ![-1,-2,-1] (by decide)
  rw [show offset (midC 1) ![-1,-2,-1] = tuple 1 ![2,4,2] by decide] at a
  have b := w ![-1,-1,-1] (by decide)
  rw [show offset (midC 1) ![-1,-1,-1] = tuple 1 ![2,3,2] by decide] at b
  have h0 := s₀.forced_root f r₀ t a b (by decide) (by decide) (by decide)
  have h1 := d.reflect_hit h0 1
  rw [q,show Serre.reflect cThree (some 1) (tuple 0 ![2,4,2]) =
    tuple 0 ![2,2,2] by decide] at h1
  have h2 := d.reflect_hit h1 2
  rw [q,show Serre.reflect cThree (some 2) (tuple 0 ![2,2,2]) =
    tuple 0 ![2,2,0] by decide] at h2
  have h3 := d.reflect_hit h2 0
  rw [q,show Serre.reflect cThree (some 0) (tuple 0 ![2,2,0]) =
    Serre.unit (some 1) + Serre.unit (some 1) by decide] at h3
  exact d.impossible f (.inl rfl) h3

end Spectrum

end QINilpotent.PaperII.Higher
