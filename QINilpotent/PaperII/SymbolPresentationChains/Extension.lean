module

public import QINilpotent.PaperII.SymbolPresentationChains.Jacobi

/-! Lifting the generators into a central extension defined by a closed form. -/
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

noncomputable def extension (H : Stratified e D i c) (h : Closed e b) : ProductLaw (Vec L × W₀) where
  op := LinearMap.mk₂ ℂ
    (fun x y => (bracketC e x.1 y.1,b (pair x.1 y.1)))
    (by intros;simp only [Prod.fst_add,map_add,LinearMap.add_apply,Prod.mk_add_mk])
    (by intros;simp only [Prod.smul_fst,map_smul,LinearMap.smul_apply,Prod.smul_mk])
    (by intros;simp only [Prod.fst_add,map_add,Prod.mk_add_mk])
    (by intros;simp only [Prod.smul_fst,map_smul,Prod.smul_mk])
  self x := Prod.ext (bracket_self H _) (by
    change b (pair x.1 x.1) = 0
    rw [alternating,map_zero])
  jacobi x y z := Prod.ext (bracket_jacobi H _ _ _) (h _ _ _)

noncomputable def splitLift (H : Stratified e D i c) (h : Closed e b) :=
  (extension H h).extend ((base i).prod 0)

noncomputable def readout (H : Stratified e D i c) (h : Closed e b) : Free (Vec V) →ₗ[ℂ] W₀ :=
  (LinearMap.snd _ _ _).comp (splitLift H h)

theorem split_fst (H : Stratified e D i c) (h : Closed e b) (f : Free (Vec V)) :
    (splitLift H h f).1 = evaluate H f := by
  induction f using free_induction with
  | gen v => rw [splitLift,ProductLaw.extend_gen,eval_gen];rfl
  | zero => rw [map_zero,map_zero];rfl
  | add v w p q => rw [map_add,Prod.fst_add,p,q,map_add]
  | mul t v p => rw [map_smul,Prod.smul_fst,p,map_smul]
  | bracket v w p q =>
    unfold splitLift at *
    rw [ProductLaw.extend_lie,eval_lie]
    exact congrArg₂ (fun x y => bracketC e x y) p q

theorem read_gen (H : Stratified e D i c) (h : Closed e b) (x : Vec V) :
    readout H h (generator _ x) = 0 := by
  rw [readout,LinearMap.comp_apply,splitLift,ProductLaw.extend_gen]
  rfl

theorem read_lie (H : Stratified e D i c) (h : Closed e b) (f g : Free (Vec V)) :
    readout H h ⁅f,g⁆ = b (pair (evaluate H f) (evaluate H g)) := by
  rw [readout,LinearMap.comp_apply,splitLift,ProductLaw.extend_lie]
  exact congrArg₂ (fun x y => b (pair x y)) (split_fst H h f) (split_fst H h g)

theorem read_brackets (h : Closed e b) (v : f ∈ brackets H) : readout H h f = 0 := by
  rw [mem_brackets] at v
  induction v using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x,y,t,rfl⟩ := m
    rw [read_lie,mem_ideal.mp t,map_zero,map_zero]
  | zero => rw [map_zero]
  | add _ _ _ _ p q => rw [map_add,p,q,add_zero]
  | smul _ _ _ p => rw [map_smul,p,smul_zero]

end SymbolComplex.Presentation

end QINilpotent.PaperII
