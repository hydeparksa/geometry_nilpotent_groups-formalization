module

public import QINilpotent.PaperII.ShortAxis.Trace

/-! The two simple root spaces and their brackets generate the derived algebra. Equivariance propagates the coroot identity to this entire algebra. -/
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

theorem half (e : Resolution M E) (q : μ (coroot α) = 4) (g : Reversal M J)
    (m : X ∈ derived (alg M)) : sandwich E X = (1/2:ℝ) • X := by
  let Z := derived (alg M) ⊓ LinearMap.ker
    (sandwich E - (1/2 : ℝ) • LinearMap.id)
  have mem (A) : A ∈ Z ↔ A ∈ derived (alg M) ∧ sandwich E A = (1/2:ℝ) • A :=
    and_congr_right (fun _ => sub_eq_zero)
  have c : BracketClosed Z := by
    intro A B u v
    rw [mem] at u v ⊢
    refine ⟨(closed_alg d.closed).ideal.closed u.1 v.1,?_⟩
    rw [← e.natural d.closed d.polar u.1,v.2,map_smul]
  have low (β) (a : β ∈ nodes M Y) : rootSpace M T (-β) ≤ Z := by
    rw [d.single,Set.mem_singleton_iff] at a
    subst β
    intro F b
    have v := e.natural d.closed d.polar (d.low b) (coroot α).val
    rw [d.half_axis e q g,map_smul,br_skew,lower_relation d.ne b,neg_smul,neg_neg,
      map_smul,smul_comm] at v
    exact (mem F).mpr ⟨d.low b,smul_right_injective _ two_ne_zero v.symm⟩
  have high (β) (a : β ∈ nodes M Y) (F) (b : F ∈ rootSpace M T (-β)) : F† ∈ Z := by
    obtain ⟨k,t⟩ := (mem F).mp (low β a b)
    exact (mem _).mpr ⟨(stable_alg d.closed d.polar).derived_stable k,
      by rw [← sandwich_adjoint,t,adj_smul]⟩
  exact ((mem X).mp (derived_generated d.toSummit c low high m)).2

end Context

end QINilpotent.PaperII.Spherical
