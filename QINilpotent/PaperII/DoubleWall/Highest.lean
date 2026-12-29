module

public import QINilpotent.PaperII.DoubleWall.Rotation

/-! Raising once after two short lowerings. The neutral skew
operator annihilates the highest line. Commuting it past the second
lowering contributes the rotation term. -/
@[expose] public section
namespace QINilpotent.PaperII.DoubleWall
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open NormedSpace
open Edge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {G : Subgroup (V ≃ₗ[ℝ] V)} {a b : V ≃ₗ[ℝ] V} {A B X Y : V →L[ℝ] V}
    {T U : Submodule ℝ (V →L[ℝ] V)}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {D : T}
    {Z : V →L[ℝ] V} {q r s : ℝ} {k n : ℕ}
    {δ γ η ξ : T →ₗ[ℝ] ℝ} {M : Submodule ℝ (V →L[ℝ] V)} {E F : Submodule ℝ V}
    {J I S : Set (T →ₗ[ℝ] ℝ)} {H : T}
    {P Q : Submodule ℝ (V →L[ℝ] V)}

structure ActivePair (G : Subgroup (V ≃ₗ[ℝ] V)) (D : T) (μ α : T →ₗ[ℝ] ℝ) : Prop
    extends Generated G D μ, Pair G D α where
  active_root : α ∈ active G D μ
  line : finrank ℝ (hSpace T μ) = 1

namespace ActivePair
variable (d : ActivePair G D μ α)
include d

theorem four : 4 ≤ μ (coroot α) := d.toPair.mark_ge_four d.toGenerated d.active_root d.line

theorem kills_rotation (u : X ∈ rootSpace G T (-α)) (v : Y ∈ rootSpace G T (-α))
    (m : x ∈ hSpace T μ) : rotation α X Y x = 0 :=
  WallLine.neutral_line (Strings.neutral d.toChamber d.ne u v).1
    (skew_adj d.toChamber d.ne u v) d.line m

theorem raise_lower (u : X ∈ rootSpace G T (-α)) (v : Y ∈ rootSpace G T (-α))
    (m : x ∈ hSpace T μ) :
    (X†) (Y x) = dot α X Y • (μ (coroot α) • x) := by
  have t := d.kills_rotation u v m
  have z := Wall.raise_zero d.toChamber d.highest d.short.1 u m
  change (X†) (Y x) - Y ((X†) x) - dot α X Y • (coroot α).val x = 0 at t
  rwa [z,map_zero,sub_zero,mem_hSpace.mp m,sub_eq_zero] at t

theorem pairing (u : X ∈ rootSpace G T (-α)) (v : Y ∈ rootSpace G T (-α))
    (m : x ∈ hSpace T μ) :
    ⟪X x,Y x⟫ = dot α X Y * (μ (coroot α) * ‖x‖^2) := by
  rw [← ContinuousLinearMap.adjoint_inner_right,d.raise_lower u v m,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem raise_square (u : X ∈ rootSpace G T (-α)) (v : Y ∈ rootSpace G T (-α))
    (m : x ∈ hSpace T μ) :
    (X†) (Y (Y x)) = br (rotation α X Y) Y x +
      ((2 * μ (coroot α) - 2) * dot α X Y) • Y x := by
  have a : (coroot α).val (Y x) = (μ (coroot α) - 2) • Y x := by
    rw [mem_hSpace.mp (root_shift v m),LinearMap.add_apply,LinearMap.neg_apply,
      coroot_value d.ne,sub_eq_add_neg]
  have z := d.kills_rotation u v m
  have t : br (rotation α X Y) Y x =
      (X†) (Y (Y x)) - Y ((X†) (Y x)) - dot α X Y • (coroot α).val (Y x) -
        Y (rotation α X Y x) := rfl
  rw [t,z,map_zero,sub_zero,a,d.raise_lower u v m,map_smul,map_smul]
  module

end ActivePair

end QINilpotent.PaperII.DoubleWall
