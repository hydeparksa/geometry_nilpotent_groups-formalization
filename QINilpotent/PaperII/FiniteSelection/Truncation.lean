module

public import QINilpotent.PaperII.FiniteSelection.Block

/-! A missing layer stops the face. The ambient step bounds all occurring multidegrees. -/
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

theorem Block.three (u : Block s₀ p 1 F₁) (v : Block s₀ p 2 F₂) (w : Block s₀ p 3 F₃)
    (h : ∀ ⦃a⦄, s₀.present a → 0 < p.score a → a none ≤ 3) :
    Selection s₀ p (F₁ ∪ F₂ ∪ F₃) := by
  constructor
  · intro a
    rw [Finset.mem_union,Finset.mem_union,u.mem,v.mem,w.mem]
    constructor
    · rintro ((⟨m,g,_⟩|⟨m,g,_⟩)|⟨m,g,_⟩) <;> exact ⟨m,g⟩
    rintro ⟨m,g⟩
    have := m.1
    have := h m g
    rcases (show a none = 1 ∨ a none = 2 ∨ a none = 3 by omega) with l|l|l
    · exact .inl (.inl ⟨m,g,l⟩)
    · exact .inl (.inr ⟨m,g,l⟩)
    exact .inr ⟨m,g,l⟩
  · exact fun a m => (Finset.mem_union.mp m).elim
      (fun r => (Finset.mem_union.mp r).elim (u.real a) (v.real a)) (w.real a)

namespace Spectrum
variable (s₀)

theorem limit_of_zero (q : stratum e (i.comp d.face.subtype) n = ⊥) (h : s₀.present a) :
    a none ≤ n := by
  by_contra! w
  obtain ⟨j,k⟩ : ∃ j : ℕ, a none = (j:ℤ)+1 := ⟨(a none-1).toNat,by omega⟩
  have r : n ≤ j := by omega
  have t : stratum e (i.comp d.face.subtype) j = ⊥ := by
    clear k
    induction r with
    | refl => exact q
    | step _ ih => simp [stratum,ih]
  exact s₀.active_iff.mp h.2 (bot_unique ((s₀.layers j _).mp t.le a k (s₀.active_iff.mp h.2)))

theorem limit_of_level (q : s₀.level n = ⊥) (h : s₀.present a) : a none ≤ n := by
  refine s₀.limit_of_zero (n := n) ?_ h
  exact Submodule.finrank_eq_zero.mp (by rw [s₀.dimension_on_face,q,finrank_bot])

theorem ambient_limit (h : s₀.present a) : a none ≤ c :=
  s₀.limit_of_zero (bot_unique ((stratum_restrict e i d.face c).trans H.stop.le)) h

end Spectrum

end QINilpotent.PaperII.Higher
