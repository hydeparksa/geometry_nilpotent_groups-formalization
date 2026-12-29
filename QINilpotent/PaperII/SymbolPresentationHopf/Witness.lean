module

public import QINilpotent.PaperII.SymbolPresentationChains.Grading
public import QINilpotent.PaperII.SymbolPresentationChains.Extension
public import QINilpotent.PaperII.SymbolPresentationChains.Functional

/-! Evaluating a homogeneous defining relation by a two-cycle of the same degree. -/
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
variable {W₀ : Type*} [AddCommGroup W₀] [Module ℂ W₀]
    {b : Vec (Chain L 2) →ₗ[ℂ] W₀}

omit [FiniteDimensional ℝ L] in
theorem degree_one (H : Stratified e D i c) (u : f ∈ part (Vec V) 1) :
    generator _ (base H.first (evaluate H f)) = f := by
  induction u using Submodule.span_induction with
  | zero => rw [map_zero,map_zero,map_zero]
  | add _ _ _ _ p t => rw [map_add,map_add,map_add,p,t]
  | smul _ _ _ t => rw [map_smul,map_smul,map_smul,t]
  | mem x m =>
    have v (n) (x) (w : Monomial (Vec V) n x) (t : n = 1) :
        generator _ (base H.first (evaluate H x)) = x := by
      cases w with
      | single v => rw [eval_gen,first_inc]
      | bracket p q => have := p.positive; have := q.positive; omega
    exact v _ _ m rfl

variable {φ : Dual ℂ (Free (Vec V))} {s : Dual ℂ (Vec (Chain L 2))}

theorem eval_word (r : Represents H φ s) (h : Closed e b) (t : q ≠ 1)
    (u : f ∈ part (Vec V) q) :
    ∃ B ∈ degree e D 2 q, bd H 1 B = -point (evaluate H f) ∧ readout H h f = b B ∧ φ f = s B := by
  induction u using Submodule.span_induction with
  | zero => exact ⟨0,Submodule.zero_mem _,by simp,by simp,by simp⟩
  | add _ _ _ _ p m =>
    obtain ⟨x,a,d,e,k⟩ := p
    obtain ⟨y,c,l,r,u⟩ := m
    exact ⟨_,Submodule.add_mem _ a c,by rw [map_add,d,l,map_add,map_add,neg_add],
      by rw [map_add,e,r,map_add],by rw [map_add,k,u,map_add]⟩
  | smul t _ _ p =>
    obtain ⟨x,a,d,e,k⟩ := p
    exact ⟨_,Submodule.smul_mem _ t a,by rw [map_smul,d,map_smul,map_smul,smul_neg],
      by rw [map_smul,e,map_smul],by rw [map_smul,k,map_smul]⟩
  | mem x m =>
    change Monomial (Vec V) q x at m
    cases m with
    | single => exact (t rfl).elim
    | bracket p v =>
      exact ⟨_,eval_pair H p.mem v.mem,by rw [pair_bd,eval_lie],read_lie H h _ _,(r.read _ _).symm⟩

theorem eval_relation (r : Represents H φ s) (h : Closed e b) (u : f ∈ source H q) :
    ∃ B ∈ (cycles e D 1 q).baseChange ℂ, readout H h f = b B ∧ φ f = s B := by
  have v := mem_ideal.mp (show f ∈ ideal H from u.1)
  by_cases z : q = 1
  · subst q
    have d := degree_one H u.2
    rw [v,map_zero,map_zero] at d
    rw [← d]
    exact ⟨0,Submodule.zero_mem _,by simp,by simp⟩
  obtain ⟨B,m,p,k,w⟩ := eval_word r h z u.2
  rw [v,map_zero,neg_zero] at p
  exact ⟨B,(cycle_iffC H).mpr ⟨p,m⟩,k,w⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
