module

public import QINilpotent.PaperII.Forms.Stokes
public import QINilpotent.PaperII.Degree.ClosedFamily

/-! Differentiating a minor in a rank-one direction. The
alternating sum is exterior multiplication by the covector. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak ContinuousAlternatingMap
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

noncomputable def minor (C : Chain L n) (α : Form L n) (A : L →L[ℝ] L) :=
  C (α.compContinuousLinearMap A)

variable [FiniteDimensional ℝ L]

theorem minor_smooth (C : Chain L n) (α : Form L n) : ContDiff ℝ ∞ (minor C α) :=
  C.contDiff.comp (smooth_pull (contDiff_const (c := α)) contDiff_id)

theorem pull_rank_one (α : Form L (n+1)) (A : L →L[ℝ] L) (ξ : L →L[ℝ] ℝ) (u : L) :
    fderiv ℝ (fun M => α.compContinuousLinearMap M) A (ξ.smulRight u) =
      wedge ξ ((α.curryLeft u).compContinuousLinearMap A) := by
  apply ContinuousAlternatingMap.ext
  intro v
  let E : (L →L[ℝ] L) →L[ℝ] (Fin (n+1) → L) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ L (v j)
  have d := ((simple v).hasFDerivAt.comp A
    (((smooth_pull (contDiff_const (c := α)) contDiff_id).differentiable (by simp) A).hasFDerivAt))
  have a := (α.toContinuousMultilinearMap.hasFDerivAt (E A)).comp A E.hasFDerivAt
  have eq := DFunLike.congr_fun (d.unique a) (ξ.smulRight u)
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply] at eq
  refine eq.trans ?_
  rw [wedge_apply]
  apply Finset.sum_congr rfl
  intro j _
  change α (Function.update (A ∘ v) j (ξ (v j) • u)) = _
  rw [map_update_smul,← Fin.insertNth_removeNth,map_insertNth,compContinuousLinearMap_apply,
    curryLeft_apply_apply,smul_comm]
  rfl

theorem minor_rank_one (C : Chain L (n+1)) (α : Form L (n+1))
    (A : L →L[ℝ] L) (ξ : L →L[ℝ] ℝ) (u : L) :
    fderiv ℝ (minor C α) A (ξ.smulRight u) =
      C (wedge ξ ((α.curryLeft u).compContinuousLinearMap A)) := by
  have d := ((smooth_pull (contDiff_const (c := α)) contDiff_id).differentiable (by simp) A)
  change fderiv ℝ (C ∘ fun M => α.compContinuousLinearMap (id M)) A _ = _
  rw [(C.hasFDerivAt.comp A d.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg C (pull_rank_one α A ξ u)

end QINilpotent.PaperII.Cartan
