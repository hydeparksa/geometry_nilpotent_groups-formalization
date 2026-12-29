module

public import QINilpotent.PaperII.ShortSelect.Theorem
public import QINilpotent.PaperII.Wall.Pairing

/-! Choose a highest vector among the lifts satisfying both tests. The resulting root need not have outside height one. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
open FaceOrbit
variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S J : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System (fullGroup H.horizontal) T R}
    {b : R} {A : V →L[ℝ] V} {γ ξ η : T →ₗ[ℝ] ℝ}

structure Leader (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : Loss.System M T R)
    (Y : T) (b : R) (γ : T →ₗ[ℝ] ℝ) (A : V →L[ℝ] V) : Prop where
  mem : A ∈ potential e i d b
  root : A ∈ rootSpace M T (-γ)
  ne : A ≠ 0
  highest : ∀ α, ∀ X ∈ potential e i d b, X ∈ rootSpace M T α → X ≠ 0 → α Y ≤ (-γ) Y

theorem leader (Y : T) (h : potential e i d b ≠ ⊥) : ∃ γ A, Leader e i d Y b γ A := by
  obtain ⟨α,X,a,k,n,r⟩ := FirstRow.maximal (M := potential e i d b) d.torus Y
    (fun _ z => FirstRow.in_algebra d b (d.part_le _ z.1)) h
    (fun Z _ z => (Actor.torus d Z).potential z)
  refine ⟨-α,X,a,by rwa [neg_neg],n,?_⟩
  rw [neg_neg]
  exact r

namespace Leader

variable (f : Leader e i d Y b γ A)
include f

theorem outside : d.label γ = b := by
  simpa only [neg_neg] using FirstRow.label f.mem.1.1 f.root f.ne

theorem acts : A ∉ Loss.annihilating (d.row 0) :=
  fun p => f.ne (d.separate f.mem.1 p)

theorem killed (p : 0 < d.height b) (v : y ∈ d.row 0) : (A†) y = 0 := by
  apply Chart.kills d.exposed (d.torus.adj_root d.closed d.polar f.root) _ v
  rwa [neg_neg,← d.eval,f.outside]

theorem commutes (a : X ∈ rootSpace (fullGroup H.horizontal) T (-α))
    (p : 0 < α Y) (q : d.label α = 0) : br (X†) A = 0 := by
  have m := d.torus.adj_root d.closed d.polar a
  rw [neg_neg] at m
  have h : Actor d (X†) := ⟨α,q,m⟩
  by_contra n
  have t := f.highest _ _ (h.potential f.mem) (root_bracket d.closed m f.root) n
  rw [LinearMap.add_apply] at t
  exact (lt_add_of_pos_left _ p).not_ge t

theorem inside (m : x ∈ d.row 0) (n : x ≠ 0) : A ∈ FirstRow.inside d b x :=
  fun _ a => (f.mem.2 _ a).1 ⟨x,m⟩ (fun w => n (congrArg Subtype.val w))

end Leader

theorem witness (g : Generated (fullGroup H.horizontal) Y μ) (j : J ⊆ nodes (fullGroup H.horizontal) Y)
    (o : Outside (fullGroup H.horizontal) Y J Z) {b : (T →ₗ[ℝ] ℝ) ⧸ Submodule.span ℝ J}
    (p : 0 < (Loss.quotient g o).height b) (m : x ∈ hSpace T μ) (n : x ≠ 0)
    (f : Leader e i (Loss.quotient g o) Y b γ A) :
    Wall.Witness (fullGroup H.horizontal) Y μ J x γ A := by
  let d := Loss.quotient g o
  have a : γ ∈ positive (fullGroup H.horizontal) Y := by
    have r : 0 < γ Z := by
      change 0 < γ d.direction
      rwa [← d.eval,f.outside]
    have q := positive_of_outside g.toChamber o f.root f.ne
      (by rw [LinearMap.neg_apply]; exact neg_lt_zero.mpr r)
    rwa [neg_neg] at q
  refine ⟨a,f.root,?_,?_,?_,?_⟩
  · rw [← Loss.quotient_row g o]
    exact f.acts
  · rw [← Loss.quotient_row g o]
    exact fun _ v => f.killed p v
  · intro α h X z
    exact f.commutes z (j h).1.1 ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span h))
  intro ξ z v r
  have q : v ∈ d.row 0 := (Loss.quotient_row g o).symm ▸ (Wall.below z r)
  have w : x ∈ d.row 0 := (Loss.quotient_row g o).symm ▸ (start_le μ J m)
  apply FirstRow.evaluate (f.inside w n) m q
  rw [show μ + -(γ + ξ) = μ - ξ + -γ by abel]
  exact root_shift f.root r

end QINilpotent.PaperII.Short
