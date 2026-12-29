module

public import QINilpotent.PaperII.ShortRoot.Basis

/-! Raisings reverse the bracket of lowerings. Both families intertwine the chamber action. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul RankOne

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : Rep M W} {f : Alt U W k} {z : W}


namespace Parameters
variable (d : Parameters M D α U)

noncomputable def bracket : U →ₗ[ℝ] Module.End ℝ U :=
  LinearMap.mk₂ ℝ (fun u v => d.read (br (d.lower u) (d.lower v)))
    (by intros; rw [map_add,map_add br,LinearMap.add_apply,map_add])
    (by intros; rw [map_smul,map_smul br,LinearMap.smul_apply,map_smul])
    (by intros; rw [map_add,map_add,map_add])
    (by intros; rw [map_smul,map_smul,map_smul])

theorem lower_bracket (u v : U) : d.lower (d.bracket u v) = br (d.lower u) (d.lower v) :=
  d.lower_read (raising_closed d.closed _ (d.member u) (d.member v))

theorem band_bracket {m : ℕ} (a : u ∈ d.band n) (b : v ∈ d.band m) :
    d.bracket u v ∈ d.band (n+m) := by
  rw [d.mem_band,d.lower_bracket,add_smul,neg_add]
  exact root_bracket d.closed (d.mem_band.mp a) (d.mem_band.mp b)

theorem change_bracket (a : A ∈ operators (Mstar M D)) (u v : U) :
    d.bracket (d.change A u) (d.change A v) = d.change A (d.bracket u v) := by
  apply d.injective
  simp only [d.lower_bracket,d.lower_change a,rot_br (mem_Mstar.mp a).1.orthogonal]

noncomputable def X (ρ : Rep M W) : U →ₗ[ℝ] Module.End ℝ W :=
  (ContinuousLinearMap.coeLM ℝ).comp (ρ.d.toLinearMap.comp d.lower)

noncomputable def R (ρ : Rep M W) : U →ₗ[ℝ] Module.End ℝ W :=
  (ContinuousLinearMap.coeLM ℝ).comp
    (ρ.d.toLinearMap.comp ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).toLinearEquiv.toLinearMap.comp
      d.lower))

theorem X_apply (ρ : Rep M W) (u : U) (w : W) : d.X ρ u w = ρ.d (d.lower u) w := rfl
theorem R_apply (ρ : Rep M W) (u : U) (w : W) : d.R ρ u w = ρ.d ((d.lower u)†) w := rfl

theorem adj (ρ : Rep M W) : Adjoints (d.X ρ) (d.R ρ) := by
  intro u v w
  rw [d.X_apply,d.R_apply,ρ.d_adj,ContinuousLinearMap.adjoint_inner_right]

theorem X_change (ρ : Rep M W) (a : A ∈ operators (Mstar M D)) (u : U) (z : W) :
    d.X ρ (d.change A u) (ρ.act A z) = ρ.act A (d.X ρ u z) := by
  rw [d.X_apply,d.X_apply,d.lower_change a,
    ρ.d_rotate d.closed (mem_Mstar.mp a).1.orthogonal (d.alg_mem u)]

theorem R_change (ρ : Rep M W) (a : A ∈ operators (Mstar M D)) (u : U) (z : W) :
    d.R ρ (d.change A u) (ρ.act A z) = ρ.act A (d.R ρ u z) := by
  rw [d.R_apply,d.R_apply,d.lower_change a,rot_adj,
    ρ.d_rotate d.closed (mem_Mstar.mp a).1.orthogonal (d.upper u)]


theorem compatible (ρ : Rep M W) : Exterior.Compatible (d.R ρ) d.bracket := by
  constructor
  · intro u v
    apply d.injective
    rw [map_neg,d.lower_bracket,d.lower_bracket,br_skew]
  · intro u v w
    apply d.injective
    simp only [map_sub,d.lower_bracket,br_jacobi (d.lower u) (d.lower v),add_sub_cancel_right]
  · intro u v z
    have t := ρ.d_br d.closed (d.upper u) (d.upper v)
    rw [← br_adj,br_skew (d.lower v),map_neg,map_neg,br_eq] at t
    rw [d.R_apply _ (d.bracket u v),d.lower_bracket]
    exact DFunLike.congr_fun t.symm z

end Parameters

end QINilpotent.PaperII.Short
