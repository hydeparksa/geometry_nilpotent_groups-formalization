module

public import QINilpotent.PaperI.EstimateEnergy.Compression
public import QINilpotent.PaperI.EstimateFlux.Size
import Mathlib.Analysis.Calculus.TaylorIntegral

/-!
# Taylor expansion against a kernel with vanishing moments

The Taylor coefficients may take values in a Banach space, in particular
in a space of derivatives. Expand one argument at a time in a fixed basis
to use the original scalar moment conditions.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {L E : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsFiniteMeasureOnCompacts ν]

private theorem diagonal_zero {n : ℕ} (T : L →L[ℝ] L) (A : L [×n]→L[ℝ] E)
    {k : L → ℝ} (hk : Continuous k)
    (h : ∀ p : L → ℂ, Poly (n+1) p → (∫ y in closedBall 0 1, k y • p y ∂ν) = 0) :
    (∫ y in closedBall 0 1, k y • A (fun _ => T y) ∂ν) = 0 := by
  induction n generalizing k with
  | zero =>
    have zero : (∫ y in closedBall 0 1, k y ∂ν) = 0 := by
      apply Complex.ofReal_injective
      have eq := Complex.ofRealCLM.integral_comp_comm (μ := ν.restrict (closedBall 0 1))
        (hk.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      rw [Complex.ofReal_zero,← Complex.ofRealCLM_apply,← eq]
      simpa only [Complex.ofRealCLM_apply,Complex.real_smul,mul_one] using h _ (.const 0 1)
    have same (y : L) : A (fun _ => T y) = A 0 := congrArg A (Subsingleton.elim _ _)
    simp_rw [same]
    rw [integral_smul_const,zero,zero_smul]
  | succ n ih =>
    let B := Module.finBasis ℝ L
    let l (i : Fin (finrank ℝ L)) := (B.coord i).comp T.toLinearMap
    let c (i : Fin (finrank ℝ L)) := A.curryLeft (B i)
    have decompose (y : L) :
        k y • A (fun _ => T y) = ∑ i, (k y * l i y) • c i (fun _ => T y) := by
      have he : A.curryLeft (T y) = ∑ i, l i y • c i := by
        have he := (congrArg A.curryLeft (B.sum_repr (T y))).symm
        rw [_root_.map_sum] at he
        simpa [l,c,Basis.coord_apply,map_smul] using he
      have eq : A (fun _ => T y) = A.curryLeft (T y) (fun _ => T y) := by
        rw [ContinuousMultilinearMap.curryLeft_apply]
        exact congrArg A (Fin.cons_self_tail (fun _ : Fin (n+1) => T y)).symm
      rw [eq,he,sum_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [mul_smul]
    simp_rw [decompose]
    have cont (i) : Continuous (fun y => k y * l i y) :=
      hk.mul (l i).toContinuousLinearMap.continuous
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      exact ih (c i) (cont i) (fun p hp => by
        simpa only [mul_smul] using h _ (.mul (l i) hp))
    · intro i _
      exact ((cont i).smul ((c i).cont.comp
        (continuous_pi fun _ => T.continuous))).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
private theorem taylor_remainder {n : ℕ} {f : L → E} (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (h : ∀ v ∈ closedBall (0 : L) 1,
      ‖iteratedFDeriv ℝ (n+1) f v‖ ≤ M)
    {y : L} (hy : ‖y‖ ≤ 1) :
    ‖f y - ∑ i ∈ Finset.range (n+1),
      (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 (fun _ => y)‖ ≤ M * ‖y‖^(n+1) := by
  have eq := map_add_eq_sum_add_integral_iteratedFDeriv (x := (0 : L)) (y := y) (n := n)
    (fun t _ => (hf.of_le (by simp)).contDiffAt)
  simp only [zero_add] at eq
  rw [eq,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n))).trans
  apply (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := M * ‖y‖^(n+1)) ?_).trans (by simp)
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  have tv : t • y ∈ closedBall (0 : L) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hy
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
    (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le))).trans
  apply ((iteratedFDeriv ℝ (n+1) f (t • y)).le_opNorm _).trans
  simpa using mul_le_mul_of_nonneg_right (h _ tv) (pow_nonneg (norm_nonneg y) (n+1))

/-- Average with a signed kernel whose first `n+1` moments vanish. -/
theorem cancel_taylor {n : ℕ} {f : L → E} (hf : ContDiff ℝ ∞ f)
    {M : ℝ} (pos : 0 ≤ M) (h : ∀ v ∈ closedBall (0 : L) 1,
      ‖iteratedFDeriv ℝ (n+1) f v‖ ≤ M)
    (T : L →L[ℝ] L) (small : ‖T‖ ≤ 1)
    {k : L → ℝ} (hk : Continuous k) (bound : ∀ y, ‖k y‖ ≤ 1)
    (cancel : ∀ p : L → ℂ, Poly (n+1) p → (∫ y in closedBall 0 1, k y • p y ∂ν) = 0) :
    ‖∫ y in closedBall 0 1, k y • f (T y) ∂ν‖ ≤
      M * ‖T‖^(n+1) * ν.real (closedBall 0 1) := by
  let c (i : ℕ) (y : L) := (i.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ i f 0 (fun _ => T y)
  let P (y : L) := ∑ i ∈ Finset.range (n+1), c i y
  have cont (i : ℕ) : Continuous (c i) := continuous_const.smul
    ((iteratedFDeriv ℝ i f 0).cont.comp (continuous_pi fun _ => T.continuous))
  have cp : Continuous P := continuous_finsetSum _ (fun i _ => cont i)
  have hc := isCompact_closedBall (0 : L) 1
  have zero : (∫ y in closedBall 0 1, k y • P y ∂ν) = 0 := by
    simp only [P,Finset.smul_sum]
    rw [integral_finsetSum (f := fun i y => k y • c i y) _ (fun i _ =>
      (hk.smul (cont i)).continuousOn.integrableOn_compact hc)]
    refine Finset.sum_eq_zero fun i hi => ?_
    have van := diagonal_zero (ν := ν) T (iteratedFDeriv ℝ i f 0) hk
      (fun p hp => cancel p (hp.mono (Finset.mem_range.mp hi)))
    simp only [c,smul_comm (k _) ((i.factorial : ℝ)⁻¹),integral_smul,van,smul_zero]
  rw [← sub_zero (∫ y in closedBall 0 1, k y • f (T y) ∂ν),← zero,
    ← integral_sub (f := fun y => k y • f (T y)) (g := fun y => k y • P y)
      ((hk.smul (hf.continuous.comp T.continuous)).continuousOn.integrableOn_compact hc)
      ((hk.smul cp).continuousOn.integrableOn_compact hc)]
  apply norm_setIntegral_le_of_norm_le_const hc.measure_lt_top
  intro y hy
  rw [← smul_sub,norm_smul]
  rw [mem_closedBall,dist_zero_right] at hy
  have le := (T.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy)
  exact (mul_le_of_le_one_left (norm_nonneg _) (bound y)).trans
    ((taylor_remainder hf h (le.trans small)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) le _) pos))

end QINilpotent.PaperI.Estimates.Heat.Energy
