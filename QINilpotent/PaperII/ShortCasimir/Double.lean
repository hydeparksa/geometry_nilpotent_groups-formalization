module

public import QINilpotent.PaperII.ShortCasimir.Scalar

/-! Expanding the adjoint double commutator shows that the sandwich contraction preserves the derived algebra. -/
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
include d

theorem double_commutator (e : Resolution M E) (X : V →L[ℝ] V) :
    ∑ i, br ((E i)†) (br (E i) X) =
    sandwich E 1 * X - sandwich E X - (sandwich E X - X * sandwich E 1) := by
  have t (i) : br ((E i)†) (br (E i) X) =
      (E i)† * 1 * E i * X - (E i)† * X * E i -
      (E i * X * (E i)† - X * (E i * 1 * (E i)†)) := by
    simp only [br_eq,mul_sub,sub_mul,mul_one,mul_assoc]
  simp only [t,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,e.turn d.closed d.polar,
    ← sandwich_apply]

theorem sandwich_mem (e : Resolution M E) (m : X ∈ derived (alg M)) :
    sandwich E X ∈ derived (alg M) := by
  have b := (closed_alg d.closed).ideal.closed
  have k : ∑ i, br ((E i)†) (br (E i) X) ∈ derived (alg M) :=
    Submodule.sum_mem _ (fun i _ =>
      b ((stable_alg d.closed d.polar).derived_stable (e.mem i)) (b (e.mem i) m))
  obtain ⟨t,a⟩ := d.casimir_scalar e
  rw [d.double_commutator e,a,smul_mul_assoc,mul_smul_comm,one_mul,mul_one] at k
  have z : (2:ℝ) • sandwich E X ∈ derived (alg M) := by
    convert Submodule.sub_mem _ (Submodule.smul_mem _ (2*t) m) k using 1
    module
  exact ((derived (alg M)).smul_mem_iff two_ne_zero).mp z

end Context

end QINilpotent.PaperII.Spherical
