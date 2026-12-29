module

public import QINilpotent.PaperII.ShortInternal.Action

/-! Irreducibility on the face. The orthogonal projection onto an invariant subspace preserves the highest weight line. The line generates the whole face under the internal lowerings. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
open Stratified Admissible Flow
open scoped InnerProduct
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X W : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {Y : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {P Q : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
variable (p : Generated M Y μ) (j : J ⊆ nodes M Y) (o : Outside M Y J H)
    (l : finrank ℝ (hSpace T μ) = 1)

def InternalSimple {R : Type*} [AddCommGroup R] [Module ℝ R] (d : Loss.System M T R) :=
  ∀ E : Submodule ℝ V, E ≤ d.row 0 → E ≠ ⊥ →
    (∀ X, Actor d X → X ∈ preserving E) → d.row 0 ≤ E

include j in
theorem generate_face (t : hSpace T μ ≤ E)
    (h : ∀ X, Actor (Loss.quotient p o) X → X ∈ preserving E) :
    (Loss.quotient p o).row 0 ≤ E := by
  rw [Loss.quotient_row]
  refine p.minimal j t ?_
  intro α m X a
  refine h X ⟨-α,?_,a⟩
  rw [map_neg,neg_eq_zero]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span m)

include j l in
theorem face_simple : InternalSimple (Loss.quotient p o) := by
  intro E m n h
  let d := Loss.quotient p o
  have t (x : V) (b : x ∈ hSpace T μ) : E.starProjection x ∈ hSpace T μ := by
    refine mem_hSpace.mpr (fun z => ?_)
    have v := h _ (Actor.torus d z)
    have e : E.starProjection (z.val x) = z.val (E.starProjection x) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (v _ (Submodule.starProjection_apply_mem _ _)) (fun w hw => ?_)
      rw [← map_sub,← ContinuousLinearMap.adjoint_inner_right,p.torus.sym z.property]
      exact Submodule.starProjection_inner_eq_zero _ _ (v _ hw)
    rw [← e,mem_hSpace.mp b z,map_smul]
  obtain ⟨x,b,u⟩ := mem_weights.mp p.highest.occurs
  change x ∈ hSpace T μ at b
  by_cases z : E.starProjection x = 0
  · have a : hSpace T μ ≤ Eᗮ := by
      rw [Span.line_eq b u l]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr
        ((Submodule.starProjection_apply_eq_zero_iff _).mp z)
    have p₁ := generate_face p j o a (fun X c => c.ortho (h _ c.transpose))
    obtain ⟨v,q,r⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    exact (r (inner_self_eq_zero.mp (p₁ (m q) v q))).elim
  apply generate_face p j o _ h
  rw [Span.line_eq (t x b) z l]
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.starProjection_apply_mem _ _)


variable {R : Type*} [AddCommGroup R] [Module ℝ R] {d : Loss.System M T R}
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {B : d.row 0 → Submodule ℝ L}

theorem InternalSimple.irreducible (s : InternalSimple d)
    (a : ∀ X, ∀ h : Actor d X, ∃ Y, ShortDirectional.Compatible B h.onFace Y) :
    ShortDirectional.Irreducible B := by
  intro U n h
  let W := U.map (d.row 0).subtype
  have t : W ≤ d.row 0 := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have b : W ≠ ⊥ := by
    obtain ⟨x,m,p⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
    exact fun r => p (Subtype.ext ((Submodule.mem_bot ℝ).mp (r.le ⟨x,m,rfl⟩)))
  have v : d.row 0 ≤ W := by
    refine s W t b ?_
    rintro X k _ ⟨x,m,rfl⟩
    obtain ⟨Y,y⟩ := a _ k
    exact ⟨_,h _ _ y _ m,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,g,e⟩ := v x.property
  exact (show y = x from Subtype.ext e) ▸ g

end QINilpotent.PaperII.Short
