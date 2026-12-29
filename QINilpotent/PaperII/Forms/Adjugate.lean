module

public import QINilpotent.PaperII.Forms.VolumeForm

/-! The contraction appearing in the source law is precisely the
classical adjugate. Testing against a coordinate covector amounts to
replacing the corresponding column by the inserted vector. This also
proves the formula at singular matrices. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open ContinuousAlternatingMap

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L] (u : Basis (Fin (n+1)) ℝ L)

noncomputable def cofactor (A : L →L[ℝ] L) (Y : L) :=
  contract (simple u) ((interior u Y).compContinuousLinearMap A)

theorem cofactor_coord (A : L →L[ℝ] L) (Y : L) (j : Fin (n+1)) :
    u.repr (cofactor u A Y) j = u.det (Function.update (A ∘ u) j Y) := by
  change (u.coord j).toContinuousLinearMap (contract _ _) = _
  rw [contract_eq,simple_apply,wedge_apply,Finset.sum_eq_single j]
  · rw [← Fin.insertNth_removeNth,u.det.map_insertNth]
    rw [show (u.coord j).toContinuousLinearMap (u j) = 1 by simp,one_mul]
    rfl
  · intro k _ h
    simp [Basis.coord_apply,h.symm]
  · simp

theorem cofactor_cramer (A : L →L[ℝ] L) (Y : L) :
    ⇑(u.repr (cofactor u A Y)) =
      (LinearMap.toMatrix u u A.toLinearMap).cramer (u.repr Y) := by
  funext j
  rw [cofactor_coord,u.det_apply,u.toMatrix_update,Matrix.cramer_apply]
  have eq : u.toMatrix (A ∘ u) = LinearMap.toMatrix u u A.toLinearMap := by
    ext k l
    rw [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  rw [eq]

theorem cofactor_adjugate (A : L →L[ℝ] L) (Y : L) :
    ⇑(u.repr (cofactor u A Y)) =
      (LinearMap.toMatrix u u A.toLinearMap).adjugate.mulVec (u.repr Y) := by
  rw [cofactor_cramer,Matrix.cramer_eq_adjugate_mulVec]

theorem mul_cofactor (A : L →L[ℝ] L) (Y : L) :
    A (cofactor u A Y) = A.det • Y := by
  apply u.repr.injective
  apply DFunLike.coe_injective
  change ⇑(u.repr (A.toLinearMap (cofactor u A Y))) = ⇑(u.repr (A.toLinearMap.det • Y))
  rw [← LinearMap.toMatrix_mulVec_repr u u,cofactor_cramer,Matrix.mulVec_cramer,
    LinearMap.det_toMatrix,map_smul]
  rfl

theorem cofactor_mul (A : L →L[ℝ] L) (Y : L) :
    cofactor u A (A Y) = A.det • Y := by
  apply u.repr.injective
  apply DFunLike.coe_injective
  change ⇑(u.repr (cofactor u A (A.toLinearMap Y))) = ⇑(u.repr (A.toLinearMap.det • Y))
  rw [cofactor_adjugate,← LinearMap.toMatrix_mulVec_repr u u,Matrix.mulVec_mulVec,
    Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,LinearMap.det_toMatrix,map_smul]
  rfl

theorem cofactor_continuous (Y : L) : Continuous (fun A => cofactor u A Y) :=
  (smooth_source (simple u) (interior u Y)).continuous

theorem cofactor_independent (v : Basis (Fin (n+1)) ℝ L) (A : L →L[ℝ] L) (Y : L) :
    cofactor u A Y = cofactor v A Y := by
  apply form_sep
  intro ξ
  rw [cofactor,cofactor,contract_eq,contract_eq,simple_apply,simple_apply]
  have hi : interior u Y = u.det v • interior v Y := by
    unfold interior
    rw [top_eq v (volumeForm u),volume_apply]
    rfl
  have pull : (interior u Y).compContinuousLinearMap A =
      u.det v • (interior v Y).compContinuousLinearMap A := by rw [hi]; rfl
  rw [pull,wedge_smul_right,smul_apply,smul_eq_mul]
  let α := wedge ξ ((interior v Y).compContinuousLinearMap A)
  change u.det v * α u = α v
  have hu : α u = α v * v.det u := by
    exact congrArg (fun β : Form L (n+1) => β u) (top_eq v α)
  rw [hu,mul_left_comm,u.det_mul_det,u.det_self,mul_one]

end QINilpotent.PaperII.Forms
