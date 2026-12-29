module

public import QINilpotent.PaperII.ShortAxis.Half

/-! A diagonal term in the norm of the Jacobi expression is a sum of squares. Orthogonal contraction removes the reversal and both vector indices. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}

namespace Contraction
variable (g : Reversal M J) (c : ClosedGroup M) (p : PolarGroup M)
    (e : Resolution M E) (b : OrthonormalBasis κ ℝ V)

include e in
theorem diagonal (v w : V) :
    ∑ j, ⟪r M J v w (b j),r M J v w (b j)⟫ =
      ∑ i, ⟪v,E i (J w)⟫ * ⟪v,E i (J w)⟫ := by
  rw [← frob_sum b,r_apply,moment_frob (moment_mem M v (J w)),← e.expand,
    sum_apply,inner_sum]
  simp only [smul_apply,real_inner_smul_right]

include g e in
theorem square (v : V) :
    ∑ j, ∑ k, ⟪r M J v (b j) (b k),r M J v (b j) (b k)⟫ =
      ∑ i, ⟪((E i)†) v,((E i)†) v⟫ := by
  simp_rw [diagonal e b v]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have f (j) : ⟪v,E i (J (b j))⟫ = ⟪J (((E i)†) v),b j⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left J,g.symm]
  simp_rw [f]
  have z := b.sum_inner_mul_inner (J (((E i)†) v)) (J (((E i)†) v))
  simp_rw [real_inner_comm (x := J (((E i)†) v))] at z
  rw [z,← ContinuousLinearMap.adjoint_inner_left J,g.symm,g.square]

end Contraction

end QINilpotent.PaperII.Spherical
