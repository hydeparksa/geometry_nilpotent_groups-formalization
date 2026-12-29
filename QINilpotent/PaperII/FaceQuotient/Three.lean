module

public import QINilpotent.PaperII.FaceQuotient.Presented

/-! The two rank-three presentations, including the spin layer with no zero internal weight. -/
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

theorem presentB (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = bThree) (t : s₀.level 1 ≠ ⊥) :
    Nonempty (Presentation bThree 0 midB (d.summit f.top) d.lowerOn d.pairing) := by
  have u := s₀.rowB1 q
  have v := s₀.rowB2 f q t
  rw [← q]
  refine s₀.presented f r₀ (s₀.faithful_spin ?_) (v.faithful ?_ two_pos)
  · rw [q]
    exact Table.coverB1 (q ▸ u.2)
  rw [q]
  exact Table.coverB2 (q ▸ v.table)

theorem presentC (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = cThree) (t : s₀.level 1 ≠ ⊥) :
    Nonempty (Presentation cThree (midC 1) (midC 2) (d.summit f.top) d.lowerOn d.pairing) := by
  have u := s₀.rowC1 f q
  have v := s₀.rowC2 f q t
  rw [← q]
  refine s₀.presented f r₀ (u.faithful ?_ one_pos) (v.faithful ?_ two_pos)
  · rw [q]
    exact Table.coverC1 (q ▸ u.table)
  rw [q]
  exact Table.coverC2 (q ▸ v.table)

end Spectrum

end QINilpotent.PaperII.Higher
