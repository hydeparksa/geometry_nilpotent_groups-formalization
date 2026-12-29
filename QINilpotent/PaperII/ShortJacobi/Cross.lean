module

public import QINilpotent.PaperII.ShortJacobi.Square

/-! Contracting one index in a cross term introduces a reversal. Contracting the other turns the reversed factors into one adjoint sandwich. -/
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

include g

theorem collapse (X : V →L[ℝ] V) (u v : V) :
    ∑ i, ⟪J (b i),u⟫ * ⟪X (b i),v⟫ = ⟪X (J u),v⟫ := by
  have a (i) : ⟪J (b i),u⟫ = ⟪J u,b i⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right J,g.symm,real_inner_comm]
  simp_rw [a,← ContinuousLinearMap.adjoint_inner_right X]
  exact b.sum_inner_mul_inner _ _

include e c p

theorem one_index (u v : V) :
    ∑ k, ⟪r M J u v (b k),r M J v (b k) u⟫ =
      ∑ i, ⟪r M J u v (J (E i v)),((E i)†) u⟫ := by
  have t (w : V) : r M J v w = ∑ i, ⟪J w,E i v⟫ • ((E i)†) :=
    (e.expand_dual c p v (J w)).symm
  simp_rw [t,sum_apply,smul_apply,inner_sum,real_inner_smul_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => collapse g b _ _ _

theorem two_indices (m : X ∈ derived (alg M)) (u v : V) :
    ∑ j, ⟪r M J u (b j) (J (X (b j))),v⟫ = -⟪sandwich E (X†) u,v⟫ := by
  simp_rw [r_apply,← e.expand_dual c p,sum_apply,smul_apply,sum_inner,real_inner_smul_left]
  rw [Finset.sum_comm,sandwich_apply,sum_apply,sum_inner,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have f := collapse g b ((E i)† * J * X) (E i u) v
  simpa only [mul_apply_eq_comp,g.twist X m,g.square,map_neg,inner_neg_left] using f

end Contraction

end QINilpotent.PaperII.Spherical
