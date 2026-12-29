module

public import QINilpotent.PaperII.ShortCasimir.Exchange
public import QINilpotent.PaperII.ImageGeneration.Derived

/-! The real commutant is scalar. Apply commutation first on the highest line, then along all simple lowering words. -/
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

theorem scalar_commutant (h : ∀ X ∈ derived (alg M), br X A = 0) : ∃ t : ℝ, A = t • 1 := by
  have b (X) (a : X ∈ alg M) : br X A = 0 := by
    obtain ⟨P,p,Q,q,rfl⟩ := centre_parts (closed_alg d.closed) (stable_alg d.closed d.polar) a
    obtain ⟨t,rfl⟩ := Short.scalar d.toGenerated d.line p
    rw [map_add,LinearMap.add_apply,h Q q,map_smul,LinearMap.smul_apply,br_eq,
      one_mul,mul_one,sub_self,smul_zero,zero_add]
  have k : A x ∈ hSpace T μ := by
    refine mem_hSpace.mpr (fun Z => ?_)
    rw [apply_br (b _ (d.torus.le Z.property)),mem_hSpace.mp d.top Z,map_smul]
    exact add_zero _
  obtain ⟨t,eq⟩ := d.scalar k
  let P := (A.toLinearMap - t • (LinearMap.id : End ℝ V)).ker
  have test (u : V) : u ∈ P ↔ A u = t • u := sub_eq_zero
  have g : cyclic M (hSpace T μ) ≤ P := by
    refine simple_suffices d.toChamber d.highest ?_ ?_
    · intro v hv
      obtain ⟨s,rfl⟩ := d.scalar hv
      rw [test,map_smul,eq,smul_comm]
    intro β _ X m v hv
    have e := apply_br (b _ m.1) v
    change X (A v) = A (X v) + 0 at e
    rw [add_zero,(test v).mp hv,map_smul] at e
    exact (test _).mpr e.symm
  rw [d.spans] at g
  exact ⟨t,ContinuousLinearMap.ext fun v => (test v).mp (g trivial)⟩

theorem casimir_scalar (e : Resolution M E) : ∃ t : ℝ, sandwich E 1 = t • 1 := by
  apply d.scalar_commutant
  intro X m
  rw [e.natural d.closed d.polar m,br_eq,mul_one,one_mul,sub_self,map_zero]

end Context

end QINilpotent.PaperII.Spherical
