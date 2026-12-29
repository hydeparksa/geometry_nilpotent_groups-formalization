module

public import QINilpotent.PaperII.SymbolPresentationIdeal.Generate
public import QINilpotent.PaperII.SymbolPresentationFree.Action

/-! Every infinitesimal graded automorphism acts on the free presentation and the quotient of relations. -/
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

noncomputable abbrev freeAction (H : Stratified e D i c) :=
  (action (Vec V)).comp (dv H)

theorem free_bracket (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (f g : Free (Vec V)) :
    freeAction H X ⁅f,g⁆ = ⁅freeAction H X f,g⁆ + ⁅f,freeAction H X g⁆ :=
  derivation_lie _ _ _

theorem free_generator (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (u : Vec V) :
    freeAction H X (generator _ u) = generator _ (dv H X u) := derivation_gen _ _

theorem free_commutator (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (p : Y' ∈ algebraC (fullGroup H.horizontal)) (f : Free (Vec V)) :
    freeAction H X' (freeAction H Y' f) =
      freeAction H Y' (freeAction H X' f) + freeAction H (comm V X' Y') f := by
  have t : dv H (comm V X' Y') = (dv H X').comp (dv H Y') - (dv H Y').comp (dv H X') := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,eq_sub_iff_add_eq']
    exact ((diffV _).leibnizC m p x).symm
  change _ = _ + derivation (dv H (comm V X' Y')) f
  rw [t,derivation_comm,LinearMap.sub_apply]
  exact (add_sub_cancel (freeAction H Y' (freeAction H X' f)) _).symm

theorem eval_action (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (f : Free (Vec V)) : evaluate H (freeAction H X' f) = dl H X' (evaluate H f) := by
  induction f using free_induction with
  | gen u => rw [free_generator,eval_gen,eval_gen,action_i H m]
  | zero => rw [map_zero,map_zero,map_zero]
  | add v w p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul t v p => rw [map_smul,map_smul,p,map_smul,map_smul]
  | bracket v w p q =>
    rw [free_bracket,map_add,eval_lie,eval_lie,eval_lie,p,q]
    exact (action_bracket H m _ _).symm

theorem ideal_action (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (u : f ∈ ideal H) : freeAction H X' f ∈ ideal H :=
  mem_ideal.mpr (by rw [eval_action H m,mem_ideal.mp u,map_zero])

theorem bracket_action (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (u : f ∈ brackets H) : freeAction H X' f ∈ brackets H := by
  rw [mem_brackets] at u
  induction u using Submodule.span_induction with
  | zero => rw [map_zero];exact Submodule.zero_mem (brackets H).toSubmodule
  | add _ _ _ _ p t => rw [map_add]; exact (brackets H).toSubmodule.add_mem p t
  | smul _ _ _ t => rw [map_smul];exact (brackets H).toSubmodule.smul_mem _ t
  | mem _ v =>
    obtain ⟨x,y,t,rfl⟩ := v
    rw [free_bracket]
    exact (brackets H).toSubmodule.add_mem (bracket_mem t _) (bracket_mem (ideal_action H m t) _)

noncomputable def sourceAction (H : Stratified e D i c) (q : ℕ)
    (m : X' ∈ algebraC (fullGroup H.horizontal)) : End ℂ (source H q) :=
  (freeAction H X').restrict (fun _ v => ⟨ideal_action H m v.1,derivation_preserves _ v.2⟩)

noncomputable def relAction (H : Stratified e D i c) (q : ℕ)
    (m : X' ∈ algebraC (fullGroup H.horizontal)) : End ℂ (Relations H q) :=
  (smaller H q).mapQ (smaller H q) (sourceAction H q m) (fun _ u => bracket_action H m u)

theorem relAction_mk (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (f : source H q) :
    relAction H q m ((smaller H q).mkQ f) = (smaller H q).mkQ (sourceAction H q m f) := rfl

end SymbolComplex.Presentation

end QINilpotent.PaperII
