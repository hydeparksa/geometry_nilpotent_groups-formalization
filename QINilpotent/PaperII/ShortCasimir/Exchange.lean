module

public import QINilpotent.PaperII.ShortCasimir.Resolution

/-! The trace contraction on endomorphisms is symmetric in the dual frames and commutes with the adjoint action. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}

noncomputable def sandwich (E : ι → V →L[ℝ] V) : (V →L[ℝ] V) →ₗ[ℝ] (V →L[ℝ] V) :=
  ∑ i, ((LinearMap.mul ℝ _).flip (E i)).comp ((LinearMap.mul ℝ _) ((E i)†))

theorem sandwich_apply (X : V →L[ℝ] V) :
    sandwich E X = ∑ i, (E i)† * X * E i := by
  rw [sandwich,LinearMap.sum_apply]
  rfl

theorem sandwich_adjoint (X : V →L[ℝ] V) : (sandwich E X)† = sandwich E (X†) := by
  simp only [sandwich_apply,map_sum,adj_mul,ContinuousLinearMap.adjoint_adjoint,mul_assoc]

namespace Resolution
variable (h : Resolution M E) (c : ClosedGroup M) (p : PolarGroup M)
include h c p

theorem turn (X : V →L[ℝ] V) : ∑ i, E i * X * (E i)† = sandwich E X := by
  rw [sandwich_apply]
  have z (i) : E i * X * (E i)† =
      ∑ j, (E j)† * X * (tr (E j * E i) • (E i)†) := by
    conv_lhs => lhs; lhs; rw [← h.dual c p (h.mem i)]
    simp only [Finset.sum_mul,smul_mul_assoc,mul_smul_comm]
  simp_rw [z]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  simp_rw [cyclic (E i)]
  rw [h.dual c p (h.mem i)]

theorem exchange (a : X ∈ derived (alg M)) (Y : V →L[ℝ] V) :
    ∑ i, br X ((E i)†) * Y * E i = -∑ i, (E i)† * Y * br X (E i) := by
  have b : BracketClosed (alg M) := fun _ _ g l => c.bracket g l
  have z (i) : br X ((E i)†) * Y * E i =
      ∑ j, (E j)† * Y * (frob (E i) (br (E j) X) • E i) := by
    have m := b.ideal.closed a ((stable_alg c p).derived_stable (h.mem i))
    rw [← h.dual c p m]
    simp only [Finset.sum_mul,smul_mul_assoc,mul_smul_comm,frob_eq]
    apply Finset.sum_congr rfl
    intro j _
    rw [← tr_br,cyclic]
  simp_rw [z]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,h.proj _ (b.ideal.closed (h.mem j) a),br_skew,mul_neg]

theorem natural (a : X ∈ derived (alg M)) (Y : V →L[ℝ] V) :
    br X (sandwich E Y) = sandwich E (br X Y) := by
  simp only [sandwich_apply,map_sum,br_prod,add_mul,Finset.sum_add_distrib,h.exchange c p a]
  abel

end Resolution

end QINilpotent.PaperII.Spherical
