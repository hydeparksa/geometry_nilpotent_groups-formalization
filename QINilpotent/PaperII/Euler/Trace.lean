module

public import QINilpotent.PaperII.Euler.Minors

/-! Exterior powers read off the principal minors of each size.
This gives the alternating trace identity before passing to homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E]

open exteriorPower

theorem trace_minor (b : Basis ι ℝ E) (A : E →ₗ[ℝ] E) (n : ℕ) :
    LinearMap.trace ℝ _ (exteriorPower.map n A) =
      ∑ s : Set.powersetCard ι n, principalMinor (LinearMap.toMatrix b b A) s.val := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (b.exteriorPower n),Matrix.trace]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,basis_repr_apply,basis_apply,ιMulti_family,
    map_apply_ιMulti,ιMultiDual_apply_ιMulti]
  let e := (s.val.orderIsoOfFin s.property).toEquiv
  unfold principalMinor
  rw [← Matrix.det_submatrix_equiv_self e,← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.transpose_apply,Matrix.of_apply,Matrix.submatrix_apply,Matrix.toBlock_apply,
    LinearMap.toMatrix_apply,powersetCard.ofFinEmbEquiv_symm_apply]
  rfl

theorem det_alternating [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) :
    LinearMap.det (1 - A) = ∑ n ∈ Finset.range (finrank ℝ E+1),
      (-1)^n * LinearMap.trace ℝ _ (exteriorPower.map n A) := by
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix b,map_sub,LinearMap.toMatrix_one,det_by_size,Fintype.card_fin]
  exact Finset.sum_congr rfl fun n _ => congrArg ((-1:ℝ)^n * ·) (trace_minor b A n).symm

end QINilpotent.PaperII.Euler
