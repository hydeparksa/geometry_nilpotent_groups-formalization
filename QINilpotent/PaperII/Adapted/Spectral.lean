module

public import QINilpotent.PaperII.Adapted.Operators

/-! Diagonal operators in an orthonormal basis and their real
one-parameter groups. -/
@[expose] public section
namespace QINilpotent.PaperII.Adapted
open Module Filter Topology Set Metric
open scoped RealInnerProductSpace InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

open Variation NormedSpace

theorem flow_add (A : V →L[ℝ] V) (s t : ℝ) :
    flow A (s+t) = flow A s * flow A t := by
  let := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have comm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left _).smul_right _
  rw [flow,add_smul,exp_add_of_commute comm]
  rfl

theorem flow_eigen {A : V →L[ℝ] V} {x : V} {r : ℝ} (h : A x = r • x) (t : ℝ) :
    flow A t x = Real.exp (t*r) • x := by
  let f := fun s => flow A (-s) (Real.exp (s*r) • x)
  have d (s : ℝ) : HasDerivAt f 0 s := by
    have q := (flow_reverse A s).clm_apply
      ((((hasDerivAt_id' s).mul_const r).exp).smul_const x)
    simp only [neg_apply,ContinuousLinearMap.comp_apply,map_smul,h,smul_neg,smul_smul,one_mul,
      neg_add_cancel] at q
    simpa only [f,map_smul] using q
  have eq := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt)
    (fun s => (d s).deriv) 0 t
  simp only [f,neg_zero,flow_zero,ContinuousLinearMap.id_apply,zero_mul,Real.exp_zero,one_smul] at eq
  exact (congrArg (flow A t) eq).trans (flow_inverse A t _)

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

noncomputable def diagonal (s : ι → ℝ) : V →L[ℝ] V :=
  (b.toBasis.constr ℝ fun j => s j • b j).toContinuousLinearMap

theorem diagonal_apply (s : ι → ℝ) (j : ι) :
    diagonal b s (b j) = s j • b j := b.toBasis.constr_basis ℝ _ j

omit [FiniteDimensional ℝ V] in
theorem ext_basis {A B : V →L[ℝ] V} (h : ∀ j, A (b j) = B (b j)) : A = B := by
  have eq : A.toLinearMap = B.toLinearMap := b.toBasis.ext h
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun eq x

theorem diagonal_matrix [DecidableEq ι] (s : ι → ℝ) :
    LinearMap.toMatrix b.toBasis b.toBasis (diagonal b s).toLinearMap = Matrix.diagonal s := by
  ext j k
  rw [LinearMap.toMatrix_apply,Matrix.diagonal_apply]
  change b.toBasis.repr (diagonal b s (b k)) j = _
  rw [diagonal_apply,map_smul,show b k = b.toBasis k from rfl,b.toBasis.repr_self]
  by_cases e : j = k
  · subst j
    simp
  · simp [e]

theorem diagonal_adjoint (s : ι → ℝ) : (diagonal b s)† = diagonal b s := by
  classical
  have eq : ((diagonal b s)†).toLinearMap = (diagonal b s).toLinearMap := by
    apply (LinearMap.toMatrix b.toBasis b.toBasis).injective
    rw [← ContinuousLinearMap.adjoint_toLinearMap,LinearMap.toMatrix_adjoint,diagonal_matrix,
      Matrix.diagonal_conjTranspose,star_trivial]
  exact ContinuousLinearMap.ext fun x => LinearMap.congr_fun eq x

theorem diagonal_det (s : ι → ℝ) : (diagonal b s).det = ∏ j, s j := by
  classical
  change LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix b.toBasis,diagonal_matrix,Matrix.det_diagonal]

theorem flow_diagonal (s : ι → ℝ) (t : ℝ) :
    flow (diagonal b s) t = diagonal b (fun j => Real.exp (t*s j)) :=
  ext_basis b (fun j => (flow_eigen (diagonal_apply b s j) t).trans
    (diagonal_apply b (fun j => Real.exp (t*s j)) j).symm)

end QINilpotent.PaperII.Adapted
