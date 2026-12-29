module

public import QINilpotent.PaperII.SymbolPresentationChains.Grading
public import QINilpotent.PaperII.SymbolPresentationChains.Extension

/-! The central bracket of a homogeneous cycle lifts to a homogeneous defining relation. -/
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

noncomputable def liftable (H : Stratified e D i c) (h : Closed e b) (q : ℕ) :
    Submodule ℂ (Vec (Chain L 2)) where
  carrier := {C | ∃ f ∈ part (Vec V) q, bd H 1 C = -point (evaluate H f) ∧ readout H h f = b C}
  zero_mem' := ⟨0,Submodule.zero_mem _,by rw [map_zero,map_zero,map_zero,neg_zero],
    by rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro C D ⟨u,a,p,t⟩ ⟨v,m,r,s⟩
    exact ⟨_,Submodule.add_mem _ a m,by rw [map_add,p,r,map_add,map_add,neg_add],
      by rw [map_add,t,s,map_add]⟩
  smul_mem' := by
    rintro t C ⟨u,a,p,r⟩
    exact ⟨_,Submodule.smul_mem _ t a,by rw [map_smul,p,map_smul,map_smul,smul_neg],
      by rw [map_smul,r,map_smul]⟩

theorem lift_cycle (H : Stratified e D i c) (h : Closed e b)
    (u : B₂ ∈ degree e D 2 q) (c : bd H 1 B₂ = 0) :
    ∃ f ∈ source H q, readout H h f = b B₂ := by
  obtain ⟨f,t,r,s⟩ := pairs_of_degree H u (liftable H h q) (by
    rintro j k rfl x m y n
    exact ⟨_,part_bracket m n,by rw [eval_lie,pair_bd],read_lie H h x y⟩)
  rw [c,eq_comm,neg_eq_zero] at r
  exact ⟨f,⟨point_inj r,t⟩,s⟩

noncomputable abbrev projectionClosed (K : ChamberC H ι) (R : Cohomology H 1 q M)
    (P : Gauge H 1) : Closed e (base (R.project P)) :=
  closed_of_bd H (projected_bd R P K)

theorem read_onto (K : ChamberC H ι) (R : Cohomology H 1 q M) (P : Gauge H 1) (u : Vec M) :
    ∃ f ∈ source H q, readout H (projectionClosed K R P) f = u := by
  obtain ⟨B,rfl⟩ := base_onto R.onto u
  have p := (cycle_iffC H).mp (sub_cycle B)
  obtain ⟨f,t,r⟩ := lift_cycle H (projectionClosed K R P) p.2 p.1
  exact ⟨f,t,r.trans (sub_project R P B)⟩

end SymbolComplex.Presentation

end QINilpotent.PaperII
