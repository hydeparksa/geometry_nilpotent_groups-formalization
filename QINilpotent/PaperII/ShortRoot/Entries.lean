module

public import QINilpotent.PaperII.ShortRoot.Projection

/-! The remaining diagonal component of the mixed bracket is the torus term minus the exterior contributions of the neutral matrices. -/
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
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}


theorem scaled_coroot (h : β ≠ 0) : factor β • (coroot β).val = (sharp T β).val := by
  rw [coroot,Submodule.coe_smul_of_tower,smul_inv_smul₀ (factor_pos h).ne']

namespace Parameters
variable (d : Parameters M D α U)

variable {I J : Type*} [Fintype I] [Fintype J] {m : J → V →L[ℝ] V}
    {b : OrthonormalBasis I ℝ U} {r : I → ℕ} {l : ℕ}

include d in
theorem multiple_ne (p : 0 < n) : n • α ≠ 0 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_ne_zero (by positivity) d.ne

theorem neutral_part (a : Axes M T m)
    (p : u ∈ d.band n) (q : v ∈ d.band n) (hn : 0 < n) :
    br ((d.lower u)†) (d.lower v) =
      ⟪v,u⟫ • (sharp T (n • α)).val - ∑ l, ⟪v,d.ad (m l) u⟫ • m l := by
  have t := d.resolve a (d.multiple_ne hn) (d.mem_band.mp p) (d.mem_band.mp q)
  rw [Strings.rotation,dot_apply,d.inner,real_inner_comm v u,mul_comm (factor _),mul_smul,
    scaled_coroot (d.multiple_ne hn)] at t
  exact (sub_eq_iff_eq_add.mp t).trans (by rw [add_comm,sub_eq_add_neg])

theorem entries (a : Axes M T m) (b : OrthonormalBasis I ℝ U)
    (p : u ∈ d.band n) (q : v ∈ d.band l) (hn : 0 < n) (h : n ≤ l) :
    br ((d.lower u)†) (d.lower v) - d.lower (Exterior.transpose b d.bracket u v) =
      ⟪v,u⟫ • (sharp T (n • α)).val - ∑ j, ⟪v,d.ad (m j) u⟫ • m j := by
  rcases h.eq_or_lt with rfl|e
  · have t := d.root_mixed p q
    rw [sub_self] at t
    rw [d.project_zero b t,map_zero,sub_zero,d.neutral_part a p q hn]
  rw [d.project_lower b (d.negative p q e),sub_self,d.perp p q e,zero_smul]
  have z (j) : ⟪v,d.ad (m j) u⟫ = 0 := d.perp (d.band_ad (a.mem j).1 p) q e
  simp only [z,zero_smul,Finset.sum_const_zero,sub_zero]

end Parameters

end QINilpotent.PaperII.Short
