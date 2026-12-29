module

public import QINilpotent.PaperII.Representation.Linear

/-! A local highest-ray orbit is a positive multiple of a lowered
vector. Its coefficients against any two highest vectors are proportional
throughout the identity component. -/
@[expose] public section
namespace QINilpotent.PaperII.Representation
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}

open NormedSpace

theorem Ray.near (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (r : Regular G D) :
    ∀ᶠ A in 𝓝 1, A ∈ operators G → ∃ X ∈ lowering G D, ∃ c : ℝ, 0 < c ∧
      ρ.act A w = c • ρ.act (exp X) w := by
  filter_upwards [local_triangular t hg r] with A a
  intro b
  obtain ⟨X,x,Y,y,Z,z,rfl⟩ := a b
  obtain ⟨s,e⟩ := h.neutral_eigen t hg p y
  have l := hg.exp_mem (raising_le _ _ x)
  have m := hg.exp_mem y.1
  have n := hg.exp_mem (raising_le _ _ z)
  refine ⟨_,x,Real.exp (1*s),Real.exp_pos _,?_⟩
  rw [ρ.product (operators_mul l m) n,ρ.product l m,exp_as_flow Z,ρ.fixes hg
    (raising_le _ _ z) (h.raises z),exp_as_flow Y,ρ.eigen hg y.1 e,map_smul]

theorem Ray.lower_inner (h : Ray ρ D μ v) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ lowering G D) (w : W) :
    ⟪v,ρ.act (exp X) w⟫ = ⟪v,w⟫ := by
  rw [← ContinuousLinearMap.adjoint_inner_left,← ρ.adj,exp_as_flow,adj_flow,
    ρ.fixes hg (adj_alg hg p (raising_le _ _ x)) (h.raises (t.adj_lowering hg p x))]

theorem Ray.coefficient (h : Ray ρ D μ w) (v' : Ray ρ D ν v) (t : Torus G T)
    (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D) (a : A ∈ principal G) :
    ⟪v,ρ.act A w⟫ = ⟪w,ρ.act A w⟫ * ⟪v,w⟫ := by
  let M := LinearMap.ker ((innerSL ℝ v).toLinearMap - ⟪v,w⟫ • (innerSL ℝ w).toLinearMap)
  have m : ρ.act A w ∈ M := by
    refine ρ.vector_linear hg ?_ a
    filter_upwards [h.near t hg p r] with B b
    intro f
    obtain ⟨X,x,c,_,e⟩ := b f
    change ⟪v,ρ.act B w⟫ - ⟪v,w⟫ * ⟪w,ρ.act B w⟫ = 0
    rw [e,real_inner_smul_right,real_inner_smul_right,h.lower_inner t hg p x,
      v'.lower_inner t hg p x,real_inner_self_eq_norm_sq,h.unit]
    ring
  change ⟪v,ρ.act A w⟫ - ⟪v,w⟫ * ⟪w,ρ.act A w⟫ = 0 at m
  rw [sub_eq_zero.mp m,mul_comm]

end QINilpotent.PaperII.Representation
