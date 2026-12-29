module

public import QINilpotent.PaperII.FiniteSelection.Asymmetry

/-! The B₃ and C₃ rows contradict the sign lemma. A double bond prevents any remaining permutation of the support. -/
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

theorem excludeB (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = bThree) (b : s₀.level 1 ≠ ⊥)
    (t : Chain3 (fullGroup H.horizontal) Y α β γ 1 2) (u : d.root = ![α,β,γ]) :
    False := by
  refine (s₀.selectB f q b).scalar_obstruction f r₀ (by decide) totalB (by decide)
    (by decide) ?_ (by rw [q]; decide)
  have l := d.loss_full (a := indexB) (by decide)
  rw [u,triple_range] at l ⊢
  exact t.separates d.toChamber (by decide) (by decide) l

theorem excludeC (f : Frame (fullGroup H.horizontal) Y μ x) (r₀ : Reduction.Reduced H vol B)
    (q : d.matrix = cThree) (b : s₀.level 1 ≠ ⊥)
    (t : Chain3 (fullGroup H.horizontal) Y α β γ 2 1) (u : d.root = ![α,β,γ]) :
    False := by
  have sep (a : Option (Fin 3) → ℤ) (p : ∀ i, 0 < a i) :
      SeparatesNodes (fullGroup H.horizontal) Y (Set.range d.root) (d.loss a) := by
    have l := d.loss_full p
    rw [u,triple_range] at l ⊢
    exact t.separates d.toChamber (by decide) (by decide) l
  by_cases v : s₀.level 2 = ⊥
  · exact (s₀.selectC₂ f q b v).scalar_obstruction f r₀ (by decide) totalC₂ (by decide)
      (by decide) (sep _ (by decide)) (by rw [q]; decide)
  exact (s₀.selectC₃ f q b v).scalar_obstruction f r₀ (by decide) totalC₃ (by decide)
    (by decide) (sep _ (by decide)) (by rw [q]; decide)

end Spectrum

end QINilpotent.PaperII.Higher
