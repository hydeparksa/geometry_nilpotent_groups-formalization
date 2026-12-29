module

public import QINilpotent.PaperII.Representation.Coefficients

/-! Contraction on the cyclic span of a highest ray. Conjugation of
the lowering exponential takes place before applying the representation. -/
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

def limits (ρ : Rep G W) (D : T) (μ : T →ₗ[ℝ] ℝ) (w : W) : Submodule ℝ W where
  carrier := {v | Tendsto (fun s => (Real.exp (s * μ D))⁻¹ • ρ.act (flow D.val s) v)
    atTop (𝓝 (⟪w,v⟫ • w))}
  zero_mem' := by
    simp only [mem_ofPred_eq,map_zero,inner_zero_right,zero_smul,smul_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y h k
    simp only [mem_ofPred_eq,map_add,smul_add,inner_add_right,add_smul] at h k ⊢
    exact h.add k
  smul_mem' := by
    intro r x h
    simp only [mem_ofPred_eq,map_smul,real_inner_smul_right,mul_smul] at h ⊢
    simpa only [smul_comm r] using h.const_smul r

theorem Ray.lower_limit (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (x : X ∈ lowering G D) : ρ.act (exp X) w ∈ limits ρ D μ w := by
  have e (s : ℝ) : (Real.exp (s * μ D))⁻¹ • ρ.act (flow D.val s) (ρ.act (exp X) w) =
      ρ.act (exp (turn D.val X s)) w := by
    have d := hg.line (t.le D.property) s
    rw [← ρ.product d (hg.exp_mem (raising_le _ _ x)),exp_turn,
      ρ.product (hg.exp_mem (raising_le _ _ (turn_lower x s))) d,
      ρ.eigen hg (t.le D.property) (mem_weight_rep.mp h.eigen D),map_smul,
      inv_smul_smul₀ (Real.exp_ne_zero _)]
  change Tendsto _ _ (𝓝 (⟪w,ρ.act (exp X) w⟫ • w))
  simp only [e,h.lower_inner t hg p x,real_inner_self_eq_norm_sq,h.unit,one_pow,one_smul]
  have z := ((ρ.vector_cont w).tendsto 1).comp (contract_exp x)
  rw [ρ.one] at z
  exact z

theorem Ray.limit (h : Ray ρ D μ w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (r : Regular G D) (a : A ∈ principal G) :
    Tendsto (fun s => (Real.exp (s * μ D))⁻¹ • ρ.act (flow D.val s) (ρ.act A w))
      atTop (𝓝 (⟪w,ρ.act A w⟫ • w)) := by
  change ρ.act A w ∈ limits ρ D μ w
  refine ρ.vector_linear hg ?_ a
  filter_upwards [h.near t hg p r] with B b
  intro f
  obtain ⟨X,x,c,_,e⟩ := b f
  rw [e]
  exact Submodule.smul_mem _ _ (h.lower_limit t hg p x)

end QINilpotent.PaperII.Representation
