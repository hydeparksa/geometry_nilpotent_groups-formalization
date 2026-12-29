module

public import QINilpotent.PaperII.SymbolPresentationFree.Derivation

/-! The free presentation, its defining ideal and its homogeneous quotient of generating relations. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}

noncomputable def algebra (H : Stratified e D i c) : ProductLaw (Vec L) :=
  ⟨bracketC e,bracket_self H,bracket_jacobi H⟩

noncomputable def evaluate (H : Stratified e D i c) : Free (Vec V) →ₗ[ℂ] Vec L :=
  (algebra H).extend (base i)

omit [FiniteDimensional ℝ L]

theorem eval_gen (H : Stratified e D i c) (u : Vec V) :
    evaluate H (generator _ u) = base i u := ProductLaw.extend_gen _ _ _

theorem eval_lie (H : Stratified e D i c) (f g : Free (Vec V)) :
    evaluate H ⁅f,g⁆ = bracketC e (evaluate H f) (evaluate H g) :=
  ProductLaw.extend_lie _ _ _ _

theorem eval_onto (H : Stratified e D i c) : Function.Surjective (evaluate H) := by
  apply LinearMap.range_eq_top.mp
  apply generate_lie _ _ _ H
  · intro u
    exact ⟨_,eval_gen H u⟩
  rintro x ⟨u,rfl⟩ y ⟨v,rfl⟩
  exact ⟨_,eval_lie H u v⟩

noncomputable def ideal (H : Stratified e D i c) : LieIdeal ℂ (Free (Vec V)) where
  toSubmodule := (evaluate H).ker
  lie_mem := by
    intro x y h
    change evaluate H y = 0 at h
    change evaluate H ⁅x,y⁆ = 0
    rw [eval_lie,h,map_zero]

theorem mem_ideal : f ∈ ideal H ↔ evaluate H f = 0 := Iff.rfl

noncomputable def brackets (H : Stratified e D i c) : LieIdeal ℂ (Free (Vec V)) :=
  ⁅(⊤ : LieIdeal ℂ (Free (Vec V))),ideal H⁆

theorem bracket_mem (h : g ∈ ideal H) (f : Free (Vec V)) : ⁅f,g⁆ ∈ brackets H :=
  LieSubmodule.lie_mem_lie (I := ⊤) trivial h

theorem mem_brackets : f ∈ brackets H ↔
    f ∈ Submodule.span ℂ {z | ∃ x y : Free (Vec V), y ∈ ideal H ∧ ⁅x,y⁆ = z} := by
  change f ∈ (brackets H).toSubmodule ↔ _
  rw [brackets,LieSubmodule.lieIdeal_oper_eq_linear_span']
  simp

/-- The subspace of homogeneous relations of degree `q`. -/
noncomputable abbrev source (H : Stratified e D i c) (q : ℕ) :=
  (ideal H).toSubmodule ⊓ part (Vec V) q

noncomputable abbrev smaller (H : Stratified e D i c) (q : ℕ) :=
  (brackets H).toSubmodule.comap (source H q).subtype

/-- The degree-`q` component of the defining ideal modulo brackets with the free Lie algebra. -/
noncomputable abbrev Relations (H : Stratified e D i c) (q : ℕ) :=
  (source H q) ⧸ smaller H q

end SymbolComplex.Presentation

end QINilpotent.PaperII
