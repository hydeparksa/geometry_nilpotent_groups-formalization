module

public import QINilpotent.PaperII.Binary.Basis

/-! The compact sign and the Weyl reflection on the string. -/
@[expose] public section
namespace QINilpotent.PaperII.RankOne
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge Koszul Cut LastLowering WallVolume
open scoped Submodule

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {M : Subgroup (V ≃ₗ[ℝ] V)}
    {A B X Y Z : V →L[ℝ] V} {T : Submodule ℝ (V →L[ℝ] V)} {D : T}
    {α β μ ν : T →ₗ[ℝ] ℝ} {x y : V} {u v w : U} {k n : ℕ}

namespace Data
variable (d : Data M D α U) (h : Summit M D μ x)
variable {m q j i : ℕ}

include d h

theorem rung_change (b : Based M D μ α A) (u : U) (j : ℕ) :
    A (d.rung x u j) = d.rung x (d.change A u) j := by
  induction j with
  | zero => rw [rung_zero,rung_zero,b.top _ h.top]
  | succ j ih => rw [rung_succ,rung_succ,d.cross b.chamber,ih]

omit h in
theorem direction_sign (p : finrank ℝ U = 1) (a : ‖u‖ = 1)
    (b : A ∈ operators (Mstar M D)) :
    ∃ r : ℝ, r^2 = 1 ∧ d.change A u = r • u := by
  obtain ⟨r,g⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) p
    (show u ≠ 0 by intro f; simp [f] at a) (d.change A u)
  have f := d.isometry b u u
  rw [← g,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    a,one_pow,mul_one,← sq] at f
  exact ⟨r,f,g.symm⟩

theorem rung_axis (u : U) (j : ℕ) :
    (coroot α).val (d.rung x u j) = (μ (coroot α) - 2*j) • d.rung x u j := by
  rw [mem_hSpace.mp (d.rung_weight h u j) (coroot α),LinearMap.sub_apply,
    LinearMap.smul_apply,coroot_value d.ne,smul_eq_mul,mul_comm]

theorem rung_raise (a : ‖u‖ = 1) (j : ℕ) :
    ((d.lower u)†) (d.rung x u (j+1)) =
      ((j+1:ℝ) * (μ (coroot α) - j)) • d.rung x u j :=
  (d.normal_direction a).string d.toChamber d.ne
    (mem_hSpace.mp h.top (coroot α)) (d.kills h u) j

theorem rung_reflect (p : finrank ℝ U = 1) (a : ‖u‖ = 1)
    (e : μ (coroot α) = q) (b : j ≤ q) :
    ∃ t : ℝ, weyl (d.lower u) (d.rung x u j) = t • d.rung x u (q-j) := by
  apply d.rung_at h p a
  have f : mirror α (μ - (j:ℝ) • α) = μ - ((q-j:ℕ):ℝ) • α := by
    rw [mirror,LinearMap.sub_apply,LinearMap.smul_apply,coroot_value d.ne,
      e,smul_eq_mul,sub_sub,← add_smul,Nat.cast_sub b]
    congr 2
    ring
  rw [← f,← (d.normal_direction a).weights d.toChamber d.ne]
  exact ⟨_,d.rung_weight h u j,rfl⟩

end Data

end QINilpotent.PaperII.RankOne
