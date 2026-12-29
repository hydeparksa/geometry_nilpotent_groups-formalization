module

public import QINilpotent.PaperII.SymbolComplexCap.Divides
public import QINilpotent.PaperII.SymbolComplexCap.Lift

/-! The lifting argument forces the restrictions of the differential to vanish along each lowering operator. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H 1} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}
variable {ℓ : Dual ℂ (Vec (Chain L 1))}

theorem Divides.closed (f : Divides R P K μ ρ θ l ℓ) (h : K.Highest μ ρ)
    (z : con 1 (cov H ρ) B₂ = 0) : ℓ (bd H 1 B₂) = 0 := by
  obtain ⟨x,_,e⟩ := h.unit
  have t := f.onCycle _ (bd_bd H (ins 2 (base i x) B₂))
  have p := con_bd H ρ (ins 2 (base i x) B₂)
  rw [con_ins_unit ((cov_inc H ρ x).trans e) z] at p
  rwa [projected_bd R P K,map_zero,eq_neg_of_add_eq_zero_left p,map_neg,neg_eq_zero] at t

theorem Divides.lower (f : Divides R P K μ ρ θ l ℓ) (h : K.Highest μ ρ) (r : K.High R θ l)
    (u : K.Negative X') (v : bd H 1 B₂ = 0) : ℓ (dc H 1 X' (con 1 (cov H ρ) B₂)) = 0 := by
  have m := mem_algebra (closed_full H) u.1
  have z : (cov H ρ).comp (dl H X') = 0 := by
    apply LinearMap.ext
    intro x
    change ρ (base H.first (dl H X' x)) = 0
    rw [action_first H m]
    exact h.top _ u _
  have s := f.onCycle (dc H 2 X' B₂) (by rw [action_bd H m,v,map_zero])
  rwa [action_con H m,z,map_zero,LinearMap.zero_apply,zero_add,action_project H m,r.top _ u] at s

theorem Divides.lowered (f : Divides R P K μ ρ θ l ℓ) (h : K.Highest μ ρ) (r : K.High R θ l)
    (t : K.NoHigher μ 1 q (q • μ - θ)) (a : q • μ - θ - κ ∈ K.cone)
    (p : PureC K μ j κ C₁) (z : con 0 (cov H ρ) C₁ = 0)
    (d : q ≤ j+1) (u : K.Negative X') : ℓ (dc H 1 X' C₁) = 0 := by
  obtain ⟨B,_,v,w⟩ := cap_lift h t a p z d
  rw [← w]
  exact f.lower h r u v

end SymbolComplex

end QINilpotent.PaperII
