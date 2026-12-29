module

public import QINilpotent.PaperII.Weak.Chart
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The two real parameters in a product of exponential curves can be
differentiated in either order. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open scoped ContDiff

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem mixed_direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Z} (hf : ContDiff ℝ ∞ f) (a b : E) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => f (s • a + t • b)) 0) 0 =
      fderiv ℝ (fderiv ℝ f) 0 a b := by
  have line (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have inner (s : ℝ) :
      deriv (fun t : ℝ => f (s • a+t • b)) 0 = fderiv ℝ f (s • a) b := by
    have d := (hf.differentiable (by simp) (s • a+(0 : ℝ) • b)).hasFDerivAt
    simpa only [zero_smul,add_zero,Function.comp_def] using
      (d.comp_hasDerivAt 0 ((line b).const_add (s • a))).deriv
  simp_rw [inner]
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have d := (h.differentiable (by simp) ((0 : ℝ) • a)).hasFDerivAt.comp_hasDerivAt 0 (line a)
  simpa only [zero_smul,map_zero,add_zero,Function.comp_def] using
    (d.clm_apply (hasDerivAt_const (0 : ℝ) b)).deriv

theorem mixed {f : ℝ × ℝ → Z} (hf : ContDiff ℝ ∞ f) :
    deriv (fun s => deriv (fun t => f (s,t)) 0) 0 =
      deriv (fun t => deriv (fun s => f (s,t)) 0) 0 := by
  have symm := hf.contDiffAt (x := 0) |>.isSymmSndFDerivAt (by simp)
  have eq := (mixed_direction hf (1,0) (0,1)).trans
    ((symm.eq _ _).trans (mixed_direction hf (0,1) (1,0)).symm)
  simpa [Prod.smul_mk,Prod.mk_add_mk] using eq

end QINilpotent.PaperII.Weak
