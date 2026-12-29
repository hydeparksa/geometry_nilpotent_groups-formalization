module

public import QINilpotent.PaperII.LightChanges.Conclusion

/-! The second lowering and its trace. -/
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

noncomputable def lowerTwo (x : V) : U →ₗ[ℝ] U →ₗ[ℝ] V where
  toFun u := (d.lower u).toLinearMap.comp (d.lowerOne x)
  map_add' u v := by rw [map_add]; rfl
  map_smul' t v := by rw [map_smul]; rfl

theorem lowerTwo_apply (x : V) (u v : U) : d.lowerTwo x u v = d.lower u (d.lower v x) := rfl

noncomputable def shell (b : OrthonormalBasis I ℝ U) (x : V) : V :=
  ∑ j, d.lower (b j) (d.lower (b j) x)

theorem shell_change (b : OrthonormalBasis I ℝ U) (a : A ∈ operators (Mstar M D)) (x : V) :
    A (d.shell b x) = d.shell b (A x) := by
  simp only [shell,map_sum,d.cross a]
  exact d.trace a b (d.lowerTwo (A x)) LinearMap.id

include h

theorem second_raising (w u v : U) :
    ((d.lower w)†) (d.lower u (d.lower v x)) =
    (μ (coroot α) - 2) • (⟪w,u⟫ • d.lower v x + ⟪w,v⟫ • d.lower u x) +
      (2 * ⟪u,v⟫) • d.lower w x := by
  rw [d.mixed_action,d.first_raising h,apply_br (d.rotation_bracket w u v),d.rotates h,
    d.first_weight h,Koszul.spin,map_zero,map_smul,map_smul,map_sub,map_smul,map_smul,
    smul_apply,sub_apply,smul_apply,smul_apply]
  module

theorem second_weight (u v : U) :
    (coroot α).val (d.lower u (d.lower v x)) = (μ (coroot α) - 4) • d.lower u (d.lower v x) := by
  rw [apply_br (lower_relation d.ne (d.member u)),d.first_weight h,map_smul,smul_apply]
  module

theorem shell_weight (b : OrthonormalBasis I ℝ U) :
    (coroot α).val (d.shell b x) = (μ (coroot α) - 4) • d.shell b x := by
  simp only [shell,map_sum,d.second_weight h,Finset.smul_sum]

theorem shell_raising (b : OrthonormalBasis I ℝ U) (w : U) :
    ((d.lower w)†) (d.shell b x) =
    (2 * (μ (coroot α) - 2 + Fintype.card I)) • d.lower w x := by
  have t : ∑ j, ⟪w,b j⟫ • d.lower (b j) x = d.lower w x := by
    change ∑ j, ⟪w,b j⟫ • d.lowerOne x (b j) = d.lowerOne x w
    simp_rw [real_inner_comm _ w,← map_smul]
    rw [← map_sum,b.sum_repr']
  simp only [shell,map_sum,d.second_raising h,real_inner_self_eq_norm_sq,b.orthonormal.1,
    one_pow,mul_one,Finset.sum_add_distrib,← Finset.smul_sum,t,Finset.sum_const,
    Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  module

end Data

end QINilpotent.PaperII.RankOne
