module

public import QINilpotent.PaperII.SymbolPresentationWords.Degree

/-! The only nontrivial generating summands when marked simple words already vanish. -/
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
    {H : Stratified e D i c} {j k r q : ℕ}
    {u v : V}
    {A : L →L[ℝ] L} {X B P : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V}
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
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}
open Stratified
variable {f g z : Free (Vec V)} {P₁ : Gauge H 1} {B₂ : Vec (Chain L 2)} {C₃ : Vec (Chain L 3)}
variable {x y : Vec V} {s : ℂ}


section Order

variable (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (a : Absolute H) (h : K.Highest μ ρ)

include p b a h in
theorem HasWeight.unique_coordinates (t : HasWeight K q θ) :
    ∃! c : K.Node → ℕ, (∑ i, c i • i.val) = q • μ - θ := by
  obtain ⟨r,v⟩ := t.coordinates a h
  exact ⟨r,v,fun _ n => ChamberC.combine_injective p b (n.trans v.symm)⟩

include p b in
theorem compare_losses (r s : K.Node → ℕ) (u : (∑ i, r i • i.val) = q • μ - θ)
    (v : (∑ i, s i • i.val) = j • μ - σ) :
    (q • μ - θ) - (j • μ - σ) ∈ K.cone ↔ ∀ i, s i ≤ r i := by
  rw [← u,← v]
  exact ChamberC.coefficientwise p b r s

end Order

section Degree

variable [IsIsometricSMul G G] (d : Aligned H Y U) (a : Absolute H) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ) (w : Eig d.K.hor η x) (n : x ≠ 0)

include a bad h w n

theorem highest_degree (b : Full H k) (v : Required d.K η x k (ideal H).toSubmodule)
    (t : Highest d.K q γ) :
    q = k+1 ∧ d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  obtain ⟨j,β,u,_,r,s,m,e⟩ := terminal d a bad h t
  have g := t.weight.greater b
  have l := r.weight.bound d.chamber.polar d.hermitian a h w n v s m
  have f : q = j := by omega
  rw [← e f,← f] at s m
  exact ⟨by omega,s,m⟩

theorem quadratic (v : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z → bracketC e (base i x) (base i (dv H Z x)) = 0)
    (t : Highest d.K q γ) :
    q = 2 ∧ d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  refine highest_degree d a bad h w n (full_one H) ?_ t
  intro δ s m Z r
  exact mem_ideal.mpr ((adjoint_two H x Z).trans (v δ s m Z r))

theorem cubic (b : Full H 2) (v : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z →
      bracketC e (base i x) (bracketC e (base i x) (base i (dv H Z x))) = 0)
    (t : Highest d.K q γ) :
    q = 3 ∧ d.K.Simple (q • η - γ) ∧ d.K.Mark η (q • η - γ) := by
  refine highest_degree d a bad h w n b ?_ t
  intro δ s m Z r
  exact mem_ideal.mpr ((adjoint_three H x Z).trans (v δ s m Z r))

end Degree

end SymbolComplex.Presentation

end QINilpotent.PaperII
