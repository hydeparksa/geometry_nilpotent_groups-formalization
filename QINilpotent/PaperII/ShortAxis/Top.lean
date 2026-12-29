module

public import QINilpotent.PaperII.ShortAxis.Line

/-! The moment at the highest line lies on the coroot axis. Evaluation of the moment on that line defines a self-adjoint operator commuting with the coroot. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Z A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}
    {Y : T} {μ ν α β : T →ₗ[ℝ] ℝ} {x y : V}
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open RankOne Images
open scoped Submodule

namespace Context
variable (d : Context M Y μ α x)

noncomputable def compression (M : Subgroup (V ≃ₗ[ℝ] V)) (x : V) : V →L[ℝ] V :=
  ((ContinuousLinearMap.apply ℝ V x).toLinearMap.comp ((moment M).flip x)).toContinuousLinearMap

theorem compression_apply (v : V) : compression M x v = moment M v x x := rfl

include d

theorem compression_symm (u v : V) :
    ⟪compression M x u,v⟫ = ⟪u,compression M x v⟫ := by
  rw [compression_apply,compression_apply,real_inner_comm,
    ← moment_trace d.closed d.polar (moment_mem M u x),
    ← moment_trace d.closed d.polar (moment_mem M v x),
    ← moment_adjoint d.closed d.polar v x,← moment_adjoint d.closed d.polar u x,
    ← frob_eq,← frob_eq,frob_symm]

theorem compression_commutes (u : V) :
    (coroot α).val (compression M x u) = compression M x ((coroot α).val u) := by
  rw [compression_apply,compression_apply,apply_br
      (moment_bracket d.closed d.polar d.derived_coroot u x),d.torus.sym (coroot α).property,
    mem_hSpace.mp d.top,map_smul,map_smul,sub_apply,smul_apply]
  abel

theorem top_moment :
    ∃ k : ℝ, moment M x x = k • (coroot α).val ∧
      k * tr ((coroot α).val * (coroot α).val) = μ (coroot α) := by
  have n : br (coroot α).val (moment M x x) = 0 := by
    rw [moment_bracket d.closed d.polar d.derived_coroot,d.torus.sym (coroot α).property,
      mem_hSpace.mp d.top,map_smul,LinearMap.smul_apply,map_smul,sub_self]
  obtain ⟨k,g⟩ := d.coroot_line (moment_mem M x x) (moment_adjoint d.closed d.polar x x) n
  refine ⟨k,g,?_⟩
  have h := moment_trace d.closed d.polar d.derived_coroot x x
  rwa [g,smul_mul_assoc,map_smul,smul_eq_mul,mem_hSpace.mp d.top,real_inner_smul_right,
    real_inner_self_eq_norm_sq,d.unit,one_pow,mul_one] at h

end Context

end QINilpotent.PaperII.Spherical
