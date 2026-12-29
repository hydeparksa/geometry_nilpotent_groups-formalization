module

public import QINilpotent.PaperII.SymbolComplexRelation.Weight

/-! Short:relation and its strict-degree consequence for the full system of absolute roots. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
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
    {M : Type uv} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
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

namespace Aligned

variable [IsIsometricSMul G G] (d : Aligned H Y U) (x : Absolute H) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ)
include x bad h

theorem short_relation (r : d.K.HighWeight q γ) (t : d.K.NoHigher η 1 q (q • η - γ)) :
    d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  obtain ⟨n,M,b,c,f,R,l,w⟩ := r.row d.chamber.polar d.hermitian
  exact d.relation x bad h w n t

theorem terminal_steps (m : ℕ) (u : 2*(c+1) < q+m) (r : d.K.HighWeight q γ) :
    ∃ j β, q ≤ j ∧ (q • η - γ) - (j • η - β) ∈ d.K.cone ∧ d.K.HighWeight j β ∧
      d.K.Simple (j • η - β) ∧ d.K.Mark η (j • η - β) ∧ (q = j → γ = β) := by
  induction m generalizing q γ with
  | zero => have := r.bound d.chamber.polar; omega
  | succ m ih =>
    by_cases v : d.K.NoHigher η 1 q (q • η - γ)
    · obtain ⟨a,b⟩ := d.short_relation x bad h r v
      exact ⟨q,γ,le_rfl,by rw [sub_self]; exact zero_mem _,r,a,b,fun _ => rfl⟩
    obtain ⟨j,κ,l,t,a⟩ := r.ascends d.chamber.polar d.hermitian x h v
    obtain ⟨k,β,s,b,w,f,p,_⟩ := ih (q := j) (by omega) a
    have e := d.K.cone.add_mem t b
    rw [sub_add_sub_cancel] at e
    exact ⟨k,β,by omega,e,w,f,p,by omega⟩

theorem terminal (r : d.K.HighWeight q γ) :
    ∃ j β, q ≤ j ∧ (q • η - γ) - (j • η - β) ∈ d.K.cone ∧ d.K.HighWeight j β ∧
      d.K.Simple (j • η - β) ∧ d.K.Mark η (j • η - β) ∧ (q = j → γ = β) :=
  d.terminal_steps x bad h (2*(c+1)+1) (by omega) r

theorem consequence (r : d.K.HighWeight q γ) (m : ¬ d.K.Simple (q • η - γ)) :
    ∃ j β, q < j ∧ (q • η - γ) - (j • η - β) ∈ d.K.cone ∧ q • η - γ ≠ j • η - β ∧
      d.K.HighWeight j β ∧ d.K.Simple (j • η - β) ∧ d.K.Mark η (j • η - β) := by
  obtain ⟨j,β,a,b,t,p,n,s⟩ := d.terminal x bad h r
  have v : q • η - γ ≠ j • η - β := fun e => m (by rwa [e])
  exact ⟨j,β,a.lt_of_ne (fun e => v (by rw [s e,e])),b,v,t,p,n⟩

end Aligned

/-- An adapted absolute Cartan exists for every restricted chamber of the minimal data. -/
theorem first_relations [IsIsometricSMul G G]
    (p : Generated (fullGroup H.horizontal) Y χ)
    (f : finrank ℝ (hSpace T χ) = 1) (bad : ¬ globalAffinity D) :
    ∃ U, ∃ d : Aligned H Y U, ∃ η ρ, d.K.Highest η ρ ∧
      ∀ q γ, d.K.HighWeight q γ → d.K.NoHigher η 1 q (q • η - γ) →
        d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  obtain ⟨U,⟨d⟩⟩ := aligned p.toChamber
  obtain ⟨η,ρ,h⟩ := d.K.highest p
  exact ⟨U,d,η,ρ,h,fun _ _ => d.short_relation (absolute p f) bad h⟩

end SymbolComplex

end QINilpotent.PaperII
