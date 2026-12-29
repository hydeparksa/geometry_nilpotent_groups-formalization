module

public import QINilpotent.PaperII.RankString.CycleTest

/-! The first lowering and the root rotations on a real highest line. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)

noncomputable def lowerOne (x : V) : U →ₗ[ℝ] V where
  toFun u := d.lower u x
  map_add' u v := by rw [map_add,add_apply]
  map_smul' t v := by rw [map_smul,smul_apply]; rfl

theorem lowerOne_apply (x : V) (u : U) : d.lowerOne x u = d.lower u x := rfl

theorem commute_lower (u v : U) (y : V) :
    d.lower u (d.lower v y) = d.lower v (d.lower u y) := by
  rw [apply_br (d.reduced.commute d.toChamber (d.member u) (d.member v))]
  simp

theorem mixed_action (u v : U) (y : V) :
    ((d.lower u)†) (d.lower v y) =
      d.lower v (((d.lower u)†) y) + Strings.rotation α (d.lower u) (d.lower v) y +
        ⟪u,v⟫ • (coroot α).val y := by
  rw [Strings.rotation,d.inner,br_eq,sub_apply,sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
    smul_apply]
  abel

include h

theorem kills (u : U) : ((d.lower u)†) x = 0 :=
  h.highest.kills (mem_raising d.pos.1 (d.upper u)) h.top

theorem rotates (u v : U) : Strings.rotation α (d.lower u) (d.lower v) x = 0 :=
  WallLine.neutral_line (Strings.neutral d.toChamber d.ne (d.member u) (d.member v)).1
    (skew_adj d.toChamber d.ne (d.member u) (d.member v)) h.line h.top

theorem first_raising (u v : U) :
    ((d.lower u)†) (d.lower v x) = (⟪u,v⟫ * μ (coroot α)) • x := by
  rw [d.mixed_action,d.kills h,d.rotates h,map_zero,zero_add,zero_add,
    mem_hSpace.mp h.top (coroot α),mul_smul]

theorem first_inner (u v : U) : ⟪d.lower u x,d.lower v x⟫ = ⟪u,v⟫ * μ (coroot α) := by
  rw [← ContinuousLinearMap.adjoint_inner_right,d.first_raising h,real_inner_smul_right,
    real_inner_self_eq_norm_sq,h.unit,one_pow,mul_one]

theorem first_weight (u : U) :
    (coroot α).val (d.lower u x) = (μ (coroot α) - 2) • d.lower u x := by
  rw [apply_br (lower_relation d.ne (d.member u)),mem_hSpace.mp h.top (coroot α),
    map_smul,smul_apply,neg_smul,sub_smul,sub_eq_add_neg]

end Data

end QINilpotent.PaperII.RankOne
