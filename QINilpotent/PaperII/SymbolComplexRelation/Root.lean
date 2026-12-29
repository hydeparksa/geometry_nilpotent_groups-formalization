module

public import QINilpotent.PaperII.SymbolComplexOrbit.Space
public import QINilpotent.PaperII.SymbolComplexIdeal.Theorem
public import QINilpotent.PaperII.SymbolComplexCartan.Absolute

/-! First assertion of short:relation for absolute positive roots, with no split hypothesis. -/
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

namespace Aligned

variable [IsIsometricSMul G G]

theorem relation (d : Aligned H Y U) (x : Absolute H) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ) (r : d.K.High R γ l) (n : γ ≠ 0)
    (t : d.K.NoHigher η 1 q (q • η - γ)) :
    d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  by_contra v
  apply bad
  refine sym_restriction (fun _ m => d.chamber.polar.transpose m) x h
    (stable_orbit R l) (moves_orbit r n) ?_
  intro θ f k p
  obtain ⟨B,a,m,y⟩ := d.related r k p
  have b := m.adj.higher x h t
  rw [map_sub,map_nsmul,m.adj.fixes x h,y,a.cancel_twist] at b
  refine ⟨b.small x h,?_⟩
  by_contra z
  obtain ⟨c,w⟩ := loss_of_restriction d.chamber.polar d.hermitian x h p b z
  have e : a.twist (q • η - θ) = q • η - γ := by rw [map_sub,map_nsmul,m.fixes x h,y]
  exact v (by rw [← e];exact ⟨m.simple c,m.mark x h w⟩)

theorem relation_vector (d : Aligned H Y U) (x : Absolute H) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ) (r : d.K.Summit R γ u₁) (u : u₁ ≠ 0) (n : γ ≠ 0)
    (t : d.K.NoHigher η 1 q (q • η - γ)) :
    d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) :=
  d.relation x bad h (r.dual d.chamber.polar d.hermitian u) n t

end Aligned

end SymbolComplex

end QINilpotent.PaperII
