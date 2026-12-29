module

public import QINilpotent.PaperII.ShortMoment.Twist

/-! A finite Frobenius resolution of the derived algebra. All subsequent contractions use only the reconstruction formula. -/
@[expose] public section
namespace QINilpotent.PaperII.Spherical
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {M : Subgroup (V ≃ₗ[ℝ] V)}
    {X Y A B J : V →L[ℝ] V} {u v w z : V} {T : Submodule ℝ (V →L[ℝ] V)}
    {ι κ : Type*} [Fintype ι] [Fintype κ] {E : ι → V →L[ℝ] V}
    {b : OrthonormalBasis κ ℝ V} {s : ℝ}

structure Resolution (M : Subgroup (V ≃ₗ[ℝ] V)) (E : ι → V →L[ℝ] V) : Prop where
  mem : ∀ i, E i ∈ derived (alg M)
  proj : ∀ A ∈ derived (alg M), ∑ i, frob (E i) A • E i = A

theorem resolution (M : Subgroup (V ≃ₗ[ℝ] V)) :
    ∃ E : Fin (finrank ℝ (derived (alg M))) → V →L[ℝ] V, Resolution M E := by
  let L := derived (alg M)
  obtain ⟨f,h⟩ := RankOne.coordinates (frobCore L)
  let b := EuclideanSpace.basisFun (Fin (finrank ℝ L)) ℝ
  let g := L.subtype.comp f.toLinearMap
  have p (u v) : frob (g u) (g v) = ⟪u,v⟫ := h _ _
  refine ⟨g ∘ b,fun i => (f (b i)).property,?_⟩
  intro A hA
  obtain ⟨u,hu⟩ := f.surjective (⟨A,hA⟩ : L)
  rw [← show g u = A from congrArg Subtype.val hu]
  simp only [Function.comp_apply,p,← map_smul,← map_sum]
  exact congrArg g (b.sum_repr' u)

namespace Resolution
variable (h : Resolution M E)
include h

theorem dual (c : ClosedGroup M) (p : PolarGroup M) (a : X ∈ derived (alg M)) :
    ∑ i, tr (E i * X) • (E i)† = X := by
  have g := congrArg ContinuousLinearMap.adjoint
    (h.proj _ ((stable_alg c p).derived_stable a))
  simp only [map_sum,adj_smul,frob_eq,← adj_mul,tr_adj,
    ContinuousLinearMap.adjoint_adjoint] at g
  simp_rw [cyclic _ X]
  exact g

theorem expand (v w : V) : ∑ i, ⟪v,E i w⟫ • E i = moment M v w := by
  have t := h.proj _ (moment_mem M v w)
  simp_rw [frob_symm _ (moment M v w),moment_frob (h.mem _)] at t
  exact t

theorem expand_dual (c : ClosedGroup M) (p : PolarGroup M) (v w : V) :
    ∑ i, ⟪w,E i v⟫ • (E i)† = moment M v w := by
  have g := congrArg ContinuousLinearMap.adjoint (h.expand w v)
  simpa only [map_sum,adj_smul,moment_adjoint c p] using g

end Resolution

end QINilpotent.PaperII.Spherical
