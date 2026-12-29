module

public import QINilpotent.PaperII.Adapted.Spectral

/-! Positive powers of the Gram operator. Exponentiating the logarithms
of its eigenvalues gives the whole one-parameter group. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

open Variation

theorem symmetric_basis {A : V →L[ℝ] V} (ha : A† = A) :
    ∃ (b : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V) (s : Fin (finrank ℝ V) → ℝ),
      A = diagonal b s := by
  have h := (show IsSelfAdjoint A from ha).isSymmetric
  refine ⟨h.eigenvectorBasis rfl,h.eigenvalues rfl,ext_basis (h.eigenvectorBasis rfl) ?_⟩
  intro j
  rw [diagonal_apply]
  exact h.apply_eigenvectorBasis rfl j

theorem flow_adjoint {A : V →L[ℝ] V} (ha : A† = A) (s : ℝ) : (flow A s)† = flow A s := by
  obtain ⟨b,t,rfl⟩ := symmetric_basis ha
  rw [flow_diagonal,diagonal_adjoint]

theorem gram_det (A : V →L[ℝ] V) : (A† * A).det = |A.det|^2 := by
  rw [det_mul,det_adjoint,sq_abs,pow_two]

theorem polar_log {A : V →L[ℝ] V} (ha : A.det ≠ 0) :
    ∃ X : V →L[ℝ] V, X† = X ∧ flow X 1 = A† * A := by
  have hp : (A† * A).toLinearMap.IsPositive := by
    have q := LinearMap.isPositive_adjoint_comp_self A.toLinearMap
    rw [ContinuousLinearMap.adjoint_toLinearMap] at q
    exact q
  let b := hp.isSymmetric.eigenvectorBasis rfl
  let s := hp.isSymmetric.eigenvalues rfl
  have eq : A† * A = diagonal b s := by
    refine ext_basis b (fun j => ?_)
    rw [diagonal_apply]
    exact hp.isSymmetric.apply_eigenvectorBasis rfl j
  have prod : ∏ j, s j ≠ 0 := by
    rw [← diagonal_det b,← eq,gram_det]
    exact pow_ne_zero _ (abs_ne_zero.mpr ha)
  have pos (j) : 0 < s j := (hp.nonneg_eigenvalues rfl j).lt_of_ne
    (Finset.prod_ne_zero_iff.mp prod j (Finset.mem_univ _)).symm
  refine ⟨diagonal b (fun j => Real.log (s j)),diagonal_adjoint _ _,?_⟩
  rw [flow_diagonal,eq]
  congr 1
  funext j
  rw [one_mul,Real.exp_log (pos j)]

theorem flow_unimodular {X : V →L[ℝ] V} (hx : X† = X) (h : (flow X 1).det = 1) (t : ℝ) :
    Unimodular (flow X t) := by
  obtain ⟨b,s,rfl⟩ := symmetric_basis hx
  rw [flow_diagonal,diagonal_det,← Real.exp_sum,← Finset.mul_sum,one_mul,
    Real.exp_eq_one_iff] at h
  rw [Unimodular,flow_diagonal,diagonal_det,← Real.exp_sum,← Finset.mul_sum,h,mul_zero,
    Real.exp_zero,abs_one]

end QINilpotent.PaperII.Adapted
