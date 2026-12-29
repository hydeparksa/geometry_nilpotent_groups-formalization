module

public import QINilpotent.PaperII.SymbolPresentationHopf.Lifts
public import QINilpotent.PaperII.SymbolPresentationHopf.Witness

/-! The homogeneous Hopf formula, using lifted generators in the canonical central extension. -/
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

theorem read_kernel (u : f ∈ source H q) :
    readout H (projectionClosed K R P) f = 0 ↔ f ∈ brackets H := by
  refine ⟨?_,read_brackets _⟩
  intro t
  by_contra v
  let J := (brackets H).toSubmodule
  have n : J.mkQ f ≠ 0 := mt (Submodule.Quotient.mk_eq_zero J).mp v
  obtain ⟨l,w⟩ := Module.Projective.exists_dual_ne_zero ℂ n
  obtain ⟨b,r⟩ := represents (H := H) (φ := l.comp J.mkQ) (fun z k => by
    rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero J).mpr k,map_zero])
  obtain ⟨C,c,d,y⟩ := eval_relation r (projectionClosed K R P) u
  have e := (projected_kernel R P c).mp (d.symm.trans t)
  exact w (y.trans (r.closed.vanishes H e))

noncomputable def hopfMap : Relations H q →ₗ[ℂ] Vec M :=
  (smaller H q).liftQ ((readout H (projectionClosed K R P)).comp (source H q).subtype)
    (fun _ m => read_brackets _ m)

theorem hopf_bijective : Function.Bijective (hopfMap K R P) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x v
    obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective (smaller H q) x
    rw [Submodule.mem_bot,Submodule.Quotient.mk_eq_zero]
    exact (read_kernel K R P f.property).mp v
  intro x
  obtain ⟨f,t,r⟩ := read_onto K R P x
  exact ⟨(smaller H q).mkQ ⟨f,t⟩,r⟩

noncomputable def hopf : Relations H q ≃ₗ[ℂ] Vec M :=
  LinearEquiv.ofBijective (hopfMap K R P) (hopf_bijective K R P)

theorem hopf_mk (f : source H q) :
    hopf K R P ((smaller H q).mkQ f) = readout H (projectionClosed K R P) f.val := rfl

end SymbolComplex.Presentation

end QINilpotent.PaperII
