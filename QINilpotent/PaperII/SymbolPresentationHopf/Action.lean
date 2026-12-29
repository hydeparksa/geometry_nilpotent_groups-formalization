module

public import QINilpotent.PaperII.SymbolPresentationHopf.Isomorphism
public import QINilpotent.PaperII.SymbolPresentationIdeal.Action

/-! The Hopf isomorphism intertwines the infinitesimal action in every homogeneous degree. -/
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
    {A : L →L[ℝ] L} {X B : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable  {ρ : Dual ℂ (Vec V)} 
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
variable (K : ChamberC H ι) (R : Cohomology H 1 q M) (P : Gauge H 1)

theorem action_pair (H : Stratified e D i c) (m : X' ∈ algebraC (fullGroup H.horizontal))
    (x y : Vec L) : dc H 2 X' (pair x y) = pair (dl H X' x) y + pair x (dl H X' y) := by
  rw [pair_ins,pair_ins,pair_ins,point_action H m,dc,action_ins H m]

theorem read_action (m : X' ∈ algebraC (fullGroup H.horizontal)) (f : Free (Vec V)) :
    readout H (projectionClosed K R P) (freeAction H X' f) =
      dm R X' (readout H (projectionClosed K R P) f) := by
  induction f using free_induction with
  | gen u => rw [free_generator,read_gen,read_gen,map_zero]
  | zero => rw [map_zero,map_zero,map_zero]
  | add v w p q => rw [map_add,map_add,p,q,map_add,map_add]
  | mul t v p => rw [map_smul,map_smul,p,map_smul,map_smul]
  | bracket v w _ _ =>
    rw [free_bracket,map_add,read_lie,read_lie,read_lie,eval_action H m,eval_action H m,
      ← action_project H m R P,action_pair H m,map_add]

theorem hopf_action (m : X' ∈ algebraC (fullGroup H.horizontal)) (z : Relations H q) :
    hopf K R P (relAction H q m z) = dm R X' (hopf K R P z) := by
  obtain ⟨f,rfl⟩ := (smaller H q).mkQ_surjective z
  rw [relAction_mk,hopf_mk,hopf_mk]
  exact read_action K R P m f.val

theorem hopf_symm_action (m : X' ∈ algebraC (fullGroup H.horizontal)) (z : Vec M) :
    (hopf K R P).symm (dm R X' z) = relAction H q m ((hopf K R P).symm z) := by
  apply (hopf K R P).injective
  rw [LinearEquiv.apply_symm_apply,hopf_action,LinearEquiv.apply_symm_apply]

end SymbolComplex.Presentation

end QINilpotent.PaperII
