module

public import QINilpotent.PaperII.Degree.ClosedFamily
public import QINilpotent.PaperII.Forms.Naturality

/-! Variation of a closed form on a cylinder. Evaluating its
exterior derivative with the time vector in the first slot gives
the exterior derivative in space of the time contraction. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree Forms Weak ContinuousAlternatingMap
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}

theorem slice_deriv {U : ℝ × L → Form (ℝ × L) (n+1)} (hu : ContDiff ℝ ∞ U)
    (hd : ∀ p, extDeriv U p = 0) (t : ℝ) {β : L → Form L n} (hb : ContDiff ℝ ∞ β)
    (hβ : ∀ y v, β y v = U (t,y) (Matrix.vecCons (1,0) (fun j => (0,v j))))
    (x : L) (v : Fin (n+1) → L) :
    HasDerivAt (fun s => U (s,x) (fun j => (0,v j))) (extDeriv β x v) t := by
  let w : Fin (n+2) → ℝ × L := Matrix.vecCons (1,0) (fun j => (0,v j))
  let f (j : Fin (n+2)) (p : ℝ × L) := U p (j.removeNth w)
  have sm (j) : ContDiff ℝ ∞ (f j) := (simple (j.removeNth w)).contDiff.comp hu
  have slice (j : Fin (n+1)) :
      (fun y => f j.succ (t,y)) = fun y => β y (j.removeNth v) := by
    funext y
    rw [hβ]
    unfold f
    congr 1
    funext a
    cases a using Fin.cases with
    | zero => simp [Fin.removeNth_apply,w]
    | succ k => simp [Fin.removeNth_apply,w]
  have e := extDeriv_apply (hu.differentiable (by simp) (t,x)) w
  rw [hd,Fin.sum_univ_succ] at e
  have eq : fderiv ℝ (f 0) (t,x) (1,0) = extDeriv β x v := by
    rw [extDeriv_apply (hb.differentiable (by simp) x)]
    simp only [FunLike.coe_zero,Pi.zero_apply,zsmul_eq_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
      pow_succ,mul_neg_one,neg_mul,Finset.sum_neg_distrib] at e
    simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
    refine (sub_eq_zero.mp e.symm).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [← slice j, space_deriv (sm j.succ)]
    rfl
  rw [← eq]
  exact ((sm 0).differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

end QINilpotent.PaperII.Cartan
