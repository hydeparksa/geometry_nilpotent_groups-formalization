module

public import QINilpotent.PaperII.FiniteSelection.Four

/-! The spin layer is enumerated by its eight integral multidegrees. The remaining layer is the vector representation. -/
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
open Table
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem blockSpin (q : d.matrix = bThree) :
    Block s₀ cutB 1 (spin.filter fun a => 0 < cutB.score a) := by
  have v : Support bThree s₀.present := q ▸ s₀.support
  constructor
  · intro a
    rw [Finset.mem_filter]
    constructor
    · exact fun ⟨m,g⟩ => ⟨((s₀.rowB1 q).2 a m).1,g,(show ∀ a ∈ spin, a none = 1 by decide) a m⟩
    exact fun ⟨m,g,h⟩ => ⟨(allowedSpin v m).resolve_right (by omega),g⟩
  exact fun a h => ((s₀.rowB1 q).2 a (Finset.mem_filter.mp h).1).2

theorem selectB (f : Frame (fullGroup H.horizontal) Y μ x) (q : d.matrix = bThree)
    (b : s₀.level 1 ≠ ⊥) : Selection s₀ cutB factorsB :=
  Block.two (s₀.blockSpin q) ((s₀.rowB2 f q b).block cutB (by decide))
    (fun _ h _ => s₀.limit_of_level (s₀.stopB q le_rfl) h)

end Spectrum

end QINilpotent.PaperII.Higher
