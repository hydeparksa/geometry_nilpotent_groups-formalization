module

public import QINilpotent.PaperII.FaceImage.FaceWords
public import QINilpotent.PaperII.SerreImageLift.Backward

/-! The multigraded images span exactly the strata. A non-zero space has the indicated torus weight and obeys the Serre bound. -/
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
    {a : V ≃ₗ[ℝ] V} {A : V →L[ℝ] V} {n j k s : ℕ} {u v : L} {θ t : ℝ}
    {γ δ ξ η : T →ₗ[ℝ] ℝ} {J I : Set (T →ₗ[ℝ] ℝ)}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {σ : Action V W} {q : W →ₗ[ℝ] L} {b : ℕ} {C : Chain L n} {N : Submodule ℝ L}
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}

structure Spectrum (d : Listing (fullGroup H.horizontal) Y μ ι) (m : Model H W) where
  space : (Option ι → ℤ) → Submodule ℝ L
  layers : ∀ (n : ℕ) (N : Submodule ℝ L), stratum e (i.comp d.face.subtype) n ≤ N ↔
    ∀ a, a none = (n:ℤ)+1 → space a ≠ ⊥ → space a ≤ N
  occurs : ∀ ⦃a⦄, space a ≠ ⊥ → Serre.slice ℝ d.matrix a ≠ ⊥
  line : ∀ ⦃a⦄, space a ≠ ⊥ → 0 < d.symmetriser.sq a → finrank ℝ (space a) = 1
  backward : ∀ ⦃a b j⦄, space a ≠ ⊥ → 0 < d.symmetriser.sq a →
    a = b + Serre.unit (some j) → 0 < b none → Serre.mark d.matrix (some j) b < 0 →
    Serre.slice ℝ d.matrix b ≠ ⊥ → space b ≠ ⊥
  eigen : ∀ ⦃a⦄, 0 < a none → ∀ ⦃u⦄, u ∈ space a → ∀ Z : T,
    m.infinitesimal Z.val u = ((a none : ℝ) * μ Z - d.loss a Z) • u

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] in
theorem words_on_face (H : Stratified e D i c) (E : Submodule ℝ V) (n : ℕ) :
    let _ := ExpChart.lieRing H.smooth
    let _ := ExpChart.lieAlgebra H.smooth
    RealLayers.words (i.comp E.subtype).range n = stratum e (i.comp E.subtype) n := by
  intro chart algebra
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RealLayers.words,stratum,ih]
    congr 1
    ext z
    constructor
    · rintro ⟨_,⟨x,rfl⟩,y,m,rfl⟩
      exact ⟨x,y,m,rfl⟩
    rintro ⟨x,y,m,rfl⟩
    exact ⟨_,⟨x,rfl⟩,y,m,rfl⟩

namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem mem (h : a₀ none = (n : ℤ)+1) (k : u ∈ s₀.space a₀) :
    u ∈ stratum e (i.comp d.face.subtype) n := by
  by_cases b : s₀.space a₀ = ⊥
  · exact (b.le.trans bot_le) k
  exact (s₀.layers n _).mp le_rfl _ h b k

theorem upper (h : s₀.space a₀ ≠ ⊥) (w : ∀ j, 2 * d.scale j ≤ r) :
    d.symmetriser.sq a₀ ≤ r :=
  d.symmetriser.bound (s₀.occurs h)
    ((mul_pos two_pos (d.scale_pos none)).le.trans (w none)) w

end Spectrum

end QINilpotent.PaperII.Higher
