module

public import QINilpotent.PaperII.Orbit.Contraction

/-! The renormalised flow converges to the orthogonal projection on
the entire cyclic space. Convergence to this prescribed linear map is
itself a linear condition on the initial vector. -/
@[expose] public section
namespace QINilpotent.PaperII.Orbit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {E F W : Submodule ℝ V}

open NormedSpace

theorem lower_projection (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (u : Highest G D μ) (a : X ∈ lowering G D) (v : hSpace T μ) :
    (hSpace T μ).orthogonalProjectionOnto (exp X v.val) = v := by
  apply ext_inner_right ℝ
  intro w
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← ContinuousLinearMap.adjoint_inner_right,u.lower_fixed t hg p a w.property]
  rfl

def converging (D : T) (μ : T →ₗ[ℝ] ℝ) : Submodule ℝ V where
  carrier := {x | Tendsto (fun s => (Real.exp (s * μ D))⁻¹ • flow D.val s x)
    atTop (𝓝 ((hSpace T μ).orthogonalProjectionOnto x).val)}
  zero_mem' := by
    simp only [mem_ofPred_eq,map_zero,smul_zero]
    exact tendsto_const_nhds
  add_mem' := by
    intro x y h k
    simp only [mem_ofPred_eq,map_add,smul_add,Submodule.coe_add] at h k ⊢
    exact h.add k
  smul_mem' := by
    intro r x h
    simp only [mem_ofPred_eq,map_smul,Submodule.coe_smul_of_tower] at h ⊢
    simpa only [smul_comm r] using h.const_smul r

theorem lower_converges (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G)
    (u : Highest G D μ) (a : X ∈ lowering G D) (v : hSpace T μ) :
    exp X v.val ∈ converging D μ := by
  have e (s : ℝ) : (Real.exp (s * μ D))⁻¹ • flow D.val s (exp X v.val) =
      exp (turn D.val X s) v.val := by
    change (Real.exp (s * μ D))⁻¹ • (flow D.val s * exp X) v.val = _
    rw [exp_turn]
    change (Real.exp (s * μ D))⁻¹ • exp (turn D.val X s) (flow D.val s v.val) = _
    rw [flow_eigen (mem_hSpace.mp v.property D),map_smul,inv_smul_smul₀ (Real.exp_ne_zero _)]
  change Tendsto (fun s => (Real.exp (s * μ D))⁻¹ • flow D.val s (exp X v.val)) atTop
    (𝓝 ((hSpace T μ).orthogonalProjectionOnto (exp X v.val)).val)
  simp only [e,lower_projection t hg p u a v]
  exact ((ContinuousLinearMap.apply ℝ V v.val).continuous.tendsto 1).comp (contract_exp a)

theorem cyclic_converges (t : Torus G T) (hg : ClosedGroup G) (p : PolarGroup G) (r : Regular G D)
    (u : Highest G D μ) : cyclic G (hSpace T μ) ≤ converging D μ := by
  apply cyclic_le
  intro A a x h
  let L := (ContinuousLinearMap.apply ℝ V x).toLinearMap
  apply hg.linear (T := (converging D μ).comap L) _ a
  filter_upwards [lower_near t hg r u] with B m
  intro b
  obtain ⟨X,y,e⟩ := m b
  have z : B x ∈ push B (hSpace T μ) := ⟨x,h,rfl⟩
  rw [e] at z
  obtain ⟨v,hv,f⟩ := z
  change B x ∈ converging D μ
  rw [← f]
  exact lower_converges t hg p u y ⟨v,hv⟩

end QINilpotent.PaperII.Orbit
