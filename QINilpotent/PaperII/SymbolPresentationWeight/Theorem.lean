module

public import QINilpotent.PaperII.SymbolPresentationWeight.Basic

/-! First relations for the complex generating quotient in Paper II, §21. -/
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

section Relations

variable [IsIsometricSMul G G] (d : Aligned H Y U) (x : Absolute H) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ)
include x bad h

/-- A highest weight minimal in loss amongst the higher degrees is marked and simple. -/
theorem first_relations (r : Highest d.K q γ) (t : NoHigher d.K η q (q • η - γ)) :
    d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) :=
  d.short_relation x bad h ((highest_iff d.chamber.polar).mp r)
    ((noHigher_iff d.chamber.polar).mp t)

theorem terminal (r : Highest d.K q γ) :
    ∃ j β, q ≤ j ∧ (q • η - γ) - (j • η - β) ∈ d.K.cone ∧ Highest d.K j β ∧
      d.K.Simple (j • η - β) ∧ d.K.Mark η (j • η - β) ∧ (q = j → γ = β) := by
  obtain ⟨j,β,t,b,w,c,m,l⟩ := d.terminal x bad h ((highest_iff d.chamber.polar).mp r)
  exact ⟨j,β,t,b,(highest_iff d.chamber.polar).mpr w,c,m,l⟩

theorem consequence (r : Highest d.K q γ) (m : ¬ d.K.Simple (q • η - γ)) :
    ∃ j β, q < j ∧ (q • η - γ) - (j • η - β) ∈ d.K.cone ∧ q • η - γ ≠ j • η - β ∧
      Highest d.K j β ∧ d.K.Simple (j • η - β) ∧ d.K.Mark η (j • η - β) := by
  obtain ⟨j,β,t,b,e,w,c,l⟩ := d.consequence x bad h ((highest_iff d.chamber.polar).mp r) m
  exact ⟨j,β,t,b,e,(highest_iff d.chamber.polar).mpr w,c,l⟩

end Relations

/-- The adapted positive system can be chosen even for a nonsplit restricted chamber. -/
theorem intro_relations [IsIsometricSMul G G]
    (p : Generated (fullGroup H.horizontal) Y χ)
    (f : finrank ℝ (hSpace T χ) = 1) (bad : ¬ globalAffinity D) :
    ∃ U, ∃ d : Aligned H Y U, ∃ η ρ, d.K.Highest η ρ ∧
      ∀ q γ, Highest d.K q γ → NoHigher d.K η q (q • η - γ) →
        d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  obtain ⟨U,⟨d⟩⟩ := aligned p.toChamber
  obtain ⟨η,ρ,h⟩ := d.K.highest p
  exact ⟨U,d,η,ρ,h,fun _ _ => first_relations d (absolute p f) bad h⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
