module

public import QINilpotent.PaperII.FaceWedge.Obstruction

/-! The positive part of one stratum is read from its table of non-zero weights. -/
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
    {ι : Type*} [DecidableEq ι] [Fintype ι] {d : Listing (fullGroup H.horizontal) Y μ ι}
    {a₀ : Option ι → ℤ} {m : Model H W}
    {r₁ r₂ : List ι} {a b : Option ι → ℤ} {o l : ι} {z w : W} {P : Submodule ℝ W}
    {p : Ramp ι} {F₀ : Finset (Option ι → ℤ)}
    {s₀ : Spectrum d m} {R₁ : Finset (ι → ℤ)}
    {F₁ F₂ F₃ : Finset (Option ι → ℤ)}

structure Block (s₀ : Spectrum d m) (p : Ramp ι) (j : ℤ)
    (F₀ : Finset (Option ι → ℤ)) : Prop where
  mem : ∀ a, a ∈ F₀ ↔ s₀.present a ∧ 0 < p.score a ∧ a none = j
  real : ∀ a ∈ F₀, Serre.RealDegree d.matrix a

namespace Table

def pick (p : Ramp ι) (a : Option ι → ℤ) (R : Finset (ι → ℤ)) :=
  (R.image (offset a)).filter (fun b => 0 < p.score b)

end Table

theorem Spectrum.Contents.block (q : s₀.Contents n a R₁ j k) (p : Ramp ι)
    (g : p.score a ≤ 0) : Block s₀ p (a none) (pick p a R₁) := by
  constructor
  · intro b
    rw [pick,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨v,m,rfl⟩,h⟩
      exact ⟨q.table.lower v m,h,offset_none _ _⟩
    rintro ⟨h,t,l⟩
    obtain ⟨v,rfl⟩ := offset_exists l
    exact ⟨⟨_,(q.table.upper h).resolve_left (by rintro rfl; rw [offset_zero] at t; omega),
      rfl⟩,t⟩
  · intro b h
    obtain ⟨v,t⟩ := Finset.mem_filter.mp h
    obtain ⟨w,r,rfl⟩ := Finset.mem_image.mp v
    exact q.table.real (q.table.lower _ r) (by rintro rfl; rw [offset_zero] at t; omega)

namespace Block

theorem two (u : Block s₀ p 1 F₁) (v : Block s₀ p 2 F₂)
    (h : ∀ ⦃a⦄, s₀.present a → 0 < p.score a → a none ≤ 2) :
    Selection s₀ p (F₁ ∪ F₂) := by
  constructor
  · intro a
    rw [Finset.mem_union,u.mem,v.mem]
    constructor
    · rintro (⟨m,g,_⟩|⟨m,g,_⟩) <;> exact ⟨m,g⟩
    rintro ⟨m,g⟩
    rcases (show a none = 1 ∨ a none = 2 by have := m.1; have := h m g; omega) with l|l
    · exact .inl ⟨m,g,l⟩
    exact .inr ⟨m,g,l⟩
  · exact fun a m => (Finset.mem_union.mp m).elim (u.real a) (v.real a)

end Block

end QINilpotent.PaperII.Higher
