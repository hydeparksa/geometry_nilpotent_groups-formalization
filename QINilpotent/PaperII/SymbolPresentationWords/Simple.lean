module

public import QINilpotent.PaperII.SymbolPresentationWords.Zero

/-! A simple loss contributes exactly one lowering and an iterated adjoint. -/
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
variable {x y : Vec V} {s : ℂ}


noncomputable def adjointWord (H : Stratified e D i c) (x : Vec V) :
    ℕ → Vec (V →L[ℝ] V) →ₗ[ℂ] Free (Vec V)
  | 0 => (generator _).comp ((dv H).flip x)
  | k+1 => (LieAlgebra.ad ℂ _ (generator _ x)).comp (adjointWord H x k)

theorem adjoint_zero (H : Stratified e D i c) (x : Vec V) (Z : Vec (V →L[ℝ] V)) :
    adjointWord H x 0 Z = generator _ (dv H Z x) := rfl

theorem adjoint_succ (H : Stratified e D i c) (x : Vec V) (k : ℕ) (Z : Vec (V →L[ℝ] V)) :
    adjointWord H x (k+1) Z = ⁅generator _ x,adjointWord H x k Z⁆ := rfl

theorem adjoint_two (H : Stratified e D i c) (x : Vec V) (Z : Vec (V →L[ℝ] V)) :
    evaluate H (adjointWord H x 1 Z) = bracketC e (base i x) (base i (dv H Z x)) := by
  rw [adjoint_succ,adjoint_zero,eval_lie,eval_gen,eval_gen]

theorem adjoint_three (H : Stratified e D i c) (x : Vec V) (Z : Vec (V →L[ℝ] V)) :
    evaluate H (adjointWord H x 2 Z) =
      bracketC e (base i x) (bracketC e (base i x) (base i (dv H Z x))) := by
  rw [adjoint_succ,eval_lie,eval_gen,adjoint_two]

theorem Formula.simple (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (v : Formula K μ x q δ f) (s : K.Simple δ) :
    ∃ Z, K.At (-δ) Z ∧ f = adjointWord H x (q-1) Z := by
  induction v with
  | start t =>
    obtain ⟨Z,a,rfl⟩ := tagged_simple p b t s
    exact ⟨Z,a,rfl⟩
  | @node j k δ σ f g a t i l =>
    have u := a.mono.positive
    have r := t.mono.positive
    by_cases z : ⁅f,g⁆ = 0
    · exact ⟨0,⟨Submodule.zero_mem _,fun v => by rw [map_zero,smul_zero]⟩,by rw [z,map_zero]⟩
    rcases s.split p b a.loss t.loss rfl with e|e
    · rw [e,zero_add] at s ⊢
      obtain ⟨rfl,rfl⟩ := (a.zero e).resolve_left (fun h => z (by rw [h,zero_lie]))
      obtain ⟨Z,m,rfl⟩ := l s
      exact ⟨Z,m,by rw [show 1+k-1 = k-1+1 by omega,adjoint_succ]⟩
    rw [e,add_zero] at s ⊢
    obtain ⟨rfl,rfl⟩ := (t.zero e).resolve_left (fun h => z (by rw [h,lie_zero]))
    obtain ⟨Z,m,rfl⟩ := i s
    refine ⟨-Z,⟨Submodule.neg_mem _ m.1,fun v => by rw [map_neg,m.2 v,smul_neg]⟩,?_⟩
    rw [map_neg,show j+1-1 = j-1+1 by omega,adjoint_succ,lie_skew]

end SymbolComplex.Presentation

end QINilpotent.PaperII
