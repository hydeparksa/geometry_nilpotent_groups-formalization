module

public import QINilpotent.PaperII.SymbolComplexOrbit.Spans

/-! Central elements may mix highest vectors of the same weight. The entire descending span remains invariant. -/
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
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {χ ψ : T →ₗ[ℝ] ℝ}
variable {Γ : ChamberC H (Axes (fullGroup H.horizontal) T U)}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {F A' Z W : V →L[ℝ] V}
variable {d : Aligned H Y U}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ} {a : Adjusts d F}
variable {u₁ v₁ : Vec M} {l : Dual ℂ (Vec M)}

namespace Aligned

variable (d : Aligned H Y U)

include d in
theorem central_action (R : Cohomology H n q M) (p : Z ∈ centre (alg (fullGroup H.horizontal)))
    (m : X' ∈ semisimpleC (fullGroup H.horizontal)) (x : Vec M) :
    dm R (inc Z) (dm R X' x) = dm R X' (dm R (inc Z) x) := by
  have v := ((mem_centre (closed_alg d.chamber.closed)
    (stable_alg d.chamber.closed d.chamber.polar)).mp p).1
  have t := (diffM (closed_full H) R.ρ).leibnizC (mem_inc.mpr v)
    (mem_algebra d.chamber.closed m) x
  rwa [d.central_comm m p,map_zero,LinearMap.zero_apply,add_zero] at t

theorem central_summit (p : Z ∈ centre (alg (fullGroup H.horizontal))) (h : d.K.Summit R β u₁) :
    d.K.Summit R β (dm R (inc Z) u₁) := by
  constructor
  · intro j
    rw [ChamberC.modl,← d.central_action R p (d.K.mem j),← ChamberC.modl,h.wt j,map_smul]
  intro γ X a b
  rw [← d.central_action R p a.1,h.top _ _ a b,map_zero]

theorem central_descends (p : Z ∈ centre (alg (fullGroup H.horizontal)))
    (h : d.K.Descends R β u₁) : d.K.Descends R β (dm R (inc Z) u₁) := by
  induction h with
  | start t => exact .start (d.central_summit p t)
  | step t _ u => rw [d.central_action R p t.1];exact .step t u

theorem principal_component (p : A' ∈ MatrixGroup.principal (fullGroup H.horizontal))
    (h : d.K.Summit R β u₁) : base (actM R.ρ A') u₁ ∈ d.K.component R β := by
  apply principal_stable R _ _ p _ (ChamberC.Descends.start h).mem
  intro X x u v
  obtain ⟨B,b,C,c,rfl⟩ := centre_parts (closed_alg d.chamber.closed)
    (stable_alg d.chamber.closed d.chamber.polar) x
  rw [map_add,map_add,LinearMap.add_apply]
  refine Submodule.add_mem _ ?_ (ChamberC.component_stable (mem_inc.mpr c) v)
  suffices d.K.component R β ≤ (d.K.component R β).comap (dm R (inc B)) from this v
  exact Submodule.span_le.mpr fun _ m => (d.central_descends b m).mem

end Aligned

theorem Adjusts.Preserves.summit (m : a.Preserves) (h : d.K.Summit R β u₁) :
    d.K.Summit R (a.twist β) (base (actM R.ρ F) u₁) := by
  refine ⟨a.eigen_m h.wt,fun γ X r p => ?_⟩
  by_cases z : X = 0
  · rw [z,map_zero,LinearMap.zero_apply]
  have v := a.adj.root r
  have e := a.dm_rotate R (mem_algebra d.chamber.closed v.1) u₁
  rwa [a.inverse,h.top _ _ v (m.adj.positive r z p),map_zero] at e

theorem Aligned.orbit_match (d : Aligned H Y U) (t : d.K.High R γ l) (h : d.K.Summit R β u₁)
    (p : A' ∈ operators (fullGroup H.horizontal)) (v : l (base (actM R.ρ A') u₁) ≠ 0) :
    ∃ B, ∃ a : Adjusts d B, a.Preserves ∧ γ = a.twist β := by
  obtain ⟨A,u,B,a,rfl,m⟩ := d.oriented p
  rw [act_mul R.ρ (principal_sub _ u) a.admissible] at v
  exact ⟨B,a,m,t.separate (d.principal_component u (m.summit h)) v⟩

end SymbolComplex

end QINilpotent.PaperII
