module

public import QINilpotent.PaperII.SecondLevel.Commutation

/-! Rotations fix the trace. Raising its first descendant needs only the mixed commutator. -/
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
variable {I : Type*} [Fintype I] {b : OrthonormalBasis I ℝ U}

include h

theorem shell_rotates (b : OrthonormalBasis I ℝ U) (u v : U) :
    Strings.rotation α (d.lower u) (d.lower v) (d.shell b x) = 0 := by
  let L := Strings.rotation α (d.lower u) (d.lower v)
  have m : L ∈ skewCentraliser M T :=
    Strings.neutral d.toChamber d.ne (d.member u) (d.member v)
  have p := flow_vector L 0 (d.shell b x)
  rw [flow_unit,one_apply_eq_self] at p
  apply p.unique
  apply (hasDerivAt_const (0:ℝ) (d.shell b x)).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro t
  have z : L x = (0:ℝ) • x := (d.rotates h u v).trans (zero_smul _ _).symm
  have a : flow L t ∈ operators (Mstar M D) :=
    connected_chamber d.closed D (connected_flow d.closed ⟨L,m⟩ t)
  change flow L t (d.shell b x) = _
  rw [d.shell_change b a,
    flow_eigen z,mul_zero,Real.exp_zero,one_smul]

theorem descendant_raising (b : OrthonormalBasis I ℝ U) (u v : U) :
    ((d.lower u)†) (d.lower v (d.shell b x)) =
    (2 * (μ (coroot α) - 2 + Fintype.card I)) • d.lower v (d.lower u x) +
      (⟪u,v⟫ * (μ (coroot α) - 4)) • d.shell b x := by
  rw [d.mixed_action,d.shell_raising h b,d.shell_rotates h b,d.shell_weight h b,
    add_zero,map_smul,mul_smul ⟪u,v⟫]

theorem descendant_weight (b : OrthonormalBasis I ℝ U) (u : U) :
    (coroot α).val (d.lower u (d.shell b x)) =
    (μ (coroot α) - 6) • d.lower u (d.shell b x) := by
  rw [apply_br (lower_relation d.ne (d.member u)),d.shell_weight h b,map_smul,smul_apply]
  module

end Data

end QINilpotent.PaperII.RankOne
