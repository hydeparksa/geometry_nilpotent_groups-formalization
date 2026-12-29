module

public import QINilpotent.PaperII.Representation.Differential

/-! Weights in a representation and the action of restricted roots. -/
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

noncomputable def Rep.axis (ρ : Rep G W) (T : Submodule ℝ (V →L[ℝ] V)) :
    T →ₗ[ℝ] W →ₗ[ℝ] W :=
  (ContinuousLinearMap.coeLM ℝ).comp (ρ.d.toLinearMap.domRestrict T)

theorem mem_weight_rep : w ∈ weight (ρ.axis T) μ ↔ ∀ H : T, ρ.d H.val w = μ H • w :=
  mem_weight

theorem Rep.symmetric (ρ : Rep G W) (t : Torus G T) (H : T) : (ρ.d H.val)† = ρ.d H.val := by
  rw [← ρ.d_adj,t.sym H.property]

theorem Rep.diagonal (ρ : Rep G W) (hg : ClosedGroup G) (t : Torus G T) :
    iSupIndep (weight (ρ.axis T)) ∧ (⨆ μ, weight (ρ.axis T) μ) = ⊤ := by
  apply joint (InnerProductSpace.toCore (𝕜 := ℝ))
  · intro H x y
    change ⟪ρ.d H.val x,y⟫ = ⟪x,ρ.d H.val y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right,ρ.symmetric t H]
  · intro H D
    apply LinearMap.ext
    intro w
    have e := ρ.d_br hg (t.le H.property) (t.le D.property)
    rw [t.comm H.property D.property,map_zero,br_eq] at e
    exact DFunLike.congr_fun (sub_eq_zero.mp e.symm) w

theorem Rep.orthogonal_weights (t : Torus G T) (d : μ ≠ ν)
    (a : v ∈ weight (ρ.axis T) μ) (b : w ∈ weight (ρ.axis T) ν) : ⟪v,w⟫ = 0 := by
  obtain ⟨H,n⟩ := DFunLike.ne_iff.mp d
  have e := ContinuousLinearMap.adjoint_inner_right (ρ.d H.val) v w
  rw [ρ.symmetric t H,mem_weight_rep.mp a H,mem_weight_rep.mp b H,real_inner_smul_left,
    real_inner_smul_right] at e
  exact (mul_eq_mul_right_iff.mp e.symm).resolve_left n

theorem Rep.shift (t : Torus G T) (hg : ClosedGroup G)
    (x : X ∈ rootSpace G T α) (h : w ∈ weight (ρ.axis T) μ) :
    ρ.d X w ∈ weight (ρ.axis T) (μ+α) := by
  apply mem_weight_rep.mpr
  intro H
  have e := ρ.d_br hg (t.le H.property) x.1
  rw [x.2 H,map_smul,br_eq] at e
  have b := DFunLike.congr_fun e.symm w
  change ρ.d H.val (ρ.d X w) - ρ.d X (ρ.d H.val w) = α H • ρ.d X w at b
  rw [mem_weight_rep.mp h H,map_smul] at b
  rw [LinearMap.add_apply,add_smul,add_comm]
  exact sub_eq_iff_eq_add.mp b

theorem Rep.twist (t : Torus G T) (hg : ClosedGroup G) (n : Normalises G T A)
    (h : w ∈ weight (ρ.axis T) μ) : ρ.act A w ∈ weight (ρ.axis T) (n.twist μ) := by
  apply mem_weight_rep.mpr
  intro H
  obtain ⟨H,rfl⟩ := n.onT.surjective H
  rw [n.onT_eq,ρ.d_rotate hg n.orthogonal (t.le H.property),mem_weight_rep.mp h H,
    map_smul,n.twist_onT]

end QINilpotent.PaperII.Representation
