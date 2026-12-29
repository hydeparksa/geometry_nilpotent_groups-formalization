module

public import QINilpotent.PaperII.Detection.Raising

/-! A compact fixed vector detects a highest ray. The functional
is normalised on the small compact orbit, whereas the projective orbit
is taken under the full group. -/
@[expose] public section
namespace QINilpotent.PaperII.Detection
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Representation Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {G H : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {ρ : Rep G W} {v w : W} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ}
    {u z : W}

theorem Leading.ray (h : Leading ρ D μ u w) (t : Torus G T) (hg : ClosedGroup G)
    (p : PolarGroup G) (f : Fixed ρ H u) (i : Intermediate G H) :
    Ray ρ D μ (‖w‖⁻¹ • w) := by
  refine ⟨?_,Submodule.smul_mem _ _ h.eigen,?_,?_⟩
  · have a := norm_pos_iff.mpr h.ne
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr a.le),inv_mul_cancel₀ a.ne']
  · intro X x
    rw [map_smul]
    suffices ρ.d X w = 0 by rw [this,smul_zero]
    induction x using raising_induction with
    | mem α a X x => exact h.raised t hg p x a (f.transpose hg p i x.1)
    | zero => rw [map_zero]; rfl
    | add X Y _ _ g k =>
      rw [map_add]
      change ρ.d X w + ρ.d Y w = _
      rw [g,k,zero_add]
  · intro X x
    rw [map_smul,h.killed t hg p x.1 (f.skew hg i x.2),smul_zero]

structure Witness (ρ : Rep G W) (H : Subgroup (V ≃ₗ[ℝ] V)) (v : W) (ℓ : Dual ℝ W) : Prop where
  unit : ‖v‖ = 1
  moved : ∃ X ∈ derived (alg G), ρ.d X v ≠ 0
  projective : ∀ ⦃A⦄, A ∈ operators G → ∃ k ∈ operators (K G),
    ρ.act A v = ‖ρ.act A v‖ • ρ.act k v
  coefficient : ∀ ⦃A⦄, A ∈ operators H → ℓ (ρ.act A v) = ‖ρ.act A v‖

theorem Detects.witness (m : Detects ρ H) (hg : ClosedGroup G)
    (p : PolarGroup G) (i : Intermediate G H) : ∃ v ℓ, Witness ρ H v ℓ := by
  obtain ⟨u,f,z,n⟩ := m.moving hg p i
  obtain ⟨T,t⟩ := torus_exists G
  obtain ⟨D,r,_⟩ := t.generic hg (weight_finite (ρ.diagonal hg t).1)
  obtain ⟨μ,w,b⟩ := leading_exists ρ t hg n D
  let v := ‖w‖⁻¹ • w
  have a : Ray ρ D μ v := b.ray t hg p f i
  have l : 0 < ⟪u,v⟫ := by
    rw [real_inner_comm]
    unfold v
    rw [real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr b.ne)) b.pair
  let ℓ := ⟪u,v⟫⁻¹ • (innerSL ℝ u).toLinearMap
  refine ⟨v,ℓ,a.unit,?_,fun _ x => a.compact_intermediate t hg p r (.self G) x,?_⟩
  · by_contra! h
    exact l.ne ((Submodule.mem_orthogonal' _ _).mp z v h).symm
  · intro A x
    obtain ⟨k,hk,e⟩ := a.compact_intermediate t hg p r i x
    change ⟪u,v⟫⁻¹ * ⟪u,ρ.act A v⟫ = _
    have d : ⟪u,ρ.act A v⟫ = ‖ρ.act A v‖ * ⟪u,v⟫ := by
      conv_lhs => rw [e,real_inner_smul_right,← ContinuousLinearMap.adjoint_inner_left,
        ← ρ.adj,f (adj_K hk)]
    rw [d,mul_left_comm,inv_mul_cancel₀ l.ne',mul_one]

end QINilpotent.PaperII.Detection
