module

public import QINilpotent.PaperII.FaceImage.Existence

/-! A strict comparison excludes an entire layer. A sharp one gives a line when the diagram is connected. -/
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
    {p : Option ι → ℝ}
open Serre.Symmetriser
namespace Spectrum
variable (s₀ : Spectrum d m)
include s₀

theorem vanish (h : Comparison d.matrix none p)
    (w : ∀ j, 2 * d.scale j ≤ r)
    (b : r < d.scale none * row d.matrix p none * ((n:ℝ)+1)^2) :
    stratum e (i.comp d.face.subtype) n = ⊥ := by
  refine bot_unique ((s₀.layers n _).mpr ?_)
  intro a e m
  have v := (h.lower d.symmetriser a).trans (s₀.upper m w)
  rw [e,Int.cast_add,Int.cast_natCast,Int.cast_one] at v
  exact (b.not_ge v).elim

theorem commute (h : Comparison d.matrix none p) (w : ∀ j, 2 * d.scale j ≤ r)
    (b : r < 4 * (d.scale none * row d.matrix p none)) : Path.Commutes e i d.face := by
  have z := s₀.vanish (n := 1) h w (by push_cast; linarith)
  intro x hx y hy
  have v := mem_next_stratum (⟨x,hx⟩ : d.face)
    (mem_first_stratum e (i.comp d.face.subtype) ⟨y,hy⟩)
  rw [z] at v
  exact v

theorem equality (h : Comparison d.matrix none p) (w : ∀ j, 2 * d.scale j ≤ r)
    (b : r = d.scale none * row d.matrix p none * (a₀ none : ℝ)^2) (k : s₀.space a₀ ≠ ⊥) :
    d.symmetriser.sq a₀ = r ∧ finrank ℝ (s₀.space a₀) = 1 ∧
    ∀ j l, d.matrix.bond j l ≠ 0 → (a₀ j : ℝ) / p j = (a₀ l : ℝ) / p l := by
  have g : d.symmetriser.sq a₀ = r :=
    le_antisymm (s₀.upper k w) (b.le.trans (h.lower d.symmetriser a₀))
  exact ⟨g,s₀.line k (by rw [g]; exact (mul_pos two_pos (d.scale_pos none)).trans_le (w none)),
    fun _ _ z => h.tight d.symmetriser (g.trans b) z⟩

end Spectrum

end QINilpotent.PaperII.Higher
