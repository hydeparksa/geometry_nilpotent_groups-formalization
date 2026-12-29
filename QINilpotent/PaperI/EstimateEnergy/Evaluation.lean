module

public import QINilpotent.PaperI.EstimateEnergy.Seminorm
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Point evaluation by averaging a Taylor expansion

Expand at a variable point of the unit ball and evaluate at the origin.
Taking one derivative more than the dimension makes the remainder weight
exactly cancel the Jacobian of the radial change of variables.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure Metric Module
open scoped ContDiff Pointwise

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
private theorem taylor_eval {f : L → ℝ} (hf : ContDiff ℝ ∞ f)
    {x : L} (hx : x ∈ closedBall (0 : L) 1) (n : ℕ) :
    |f 0| ≤ (∑ k ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ k f x‖) +
      ∫ t in Icc (0:ℝ) 1, (1-t)^n * ‖iteratedFDeriv ℝ (n+1) f ((1-t) • x)‖ := by
  have hn : ‖-x‖ ≤ 1 := by simpa [mem_closedBall] using hx
  have coef (k : ℕ) (u : ℝ) : ‖(k.factorial : ℝ)⁻¹ • u‖ ≤ ‖u‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
      (by exact_mod_cast Nat.factorial_pos k))
  have ev (k : ℕ) (z : L) :
      ‖iteratedFDeriv ℝ k f z (fun _ => -x)‖ ≤ ‖iteratedFDeriv ℝ k f z‖ := by
    apply ((iteratedFDeriv ℝ k f z).le_opNorm _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    simpa using pow_le_one₀ (norm_nonneg (-x)) hn (n := k)
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (x := x) (y := -x) (n := n)
    (fun t _ => (hf.of_le (by simp)).contDiffAt)
  rw [add_neg_cancel] at h
  rw [← Real.norm_eq_abs,h]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    (coef k _).trans (ev k _))) ((coef n _).trans ?_)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply (norm_integral_le_integral_norm _).trans
  have hc := hf.continuous_iteratedFDeriv (m := n+1) (by simp)
  refine setIntegral_mono_on (Continuous.integrableOn_Icc ?_)
    (Continuous.integrableOn_Icc ?_) measurableSet_Icc ?_
  · exact (Continuous.smul (by fun_prop : Continuous (fun t : ℝ => (1-t)^n))
      ((hc.comp (continuous_const.add (continuous_id.smul continuous_const))).eval_const _)).norm
  · exact (by fun_prop : Continuous (fun t : ℝ => (1-t)^n)).mul
      (hc.comp (by fun_prop)).norm
  · intro t ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _),
      sub_smul,one_smul,smul_neg,sub_eq_add_neg x]
    exact mul_le_mul_of_nonneg_left (ev _ _) (pow_nonneg (sub_nonneg.mpr ht.2) _)

private theorem average_bound {g : L → ℝ} (hg : Continuous g) (ng : ∀ x, 0 ≤ g x) :
    let G := fun (x : L) (t : ℝ) => (1-t)^finrank ℝ L * g ((1-t) • x)
    IntegrableOn (fun x => ∫ t in Icc (0:ℝ) 1, G x t) (closedBall 0 1) ν ∧
      (∫ x in closedBall 0 1, ∫ t in Icc (0:ℝ) 1, G x t ∂volume ∂ν) ≤
      ∫ x in closedBall 0 1, g x ∂ν := by
  intro G
  let B := closedBall (0 : L) 1
  have hc : IsCompact B := isCompact_closedBall _ _
  have h : Continuous (Function.uncurry G) := by unfold G Function.uncurry; fun_prop
  have hi : Integrable (Function.uncurry G) ((ν.restrict B).prod (volume.restrict (Icc (0:ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact h.continuousOn.integrableOn_compact (hc.prod isCompact_Icc)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap hi]
  have sub : ∀ t ∈ Ico (0:ℝ) 1, (∫ x in B, G x t ∂ν) ≤ ∫ x in B, g x ∂ν := by
    intro t ht
    have hu := sub_pos.mpr ht.2
    have hv := sub_le_self (1:ℝ) ht.1
    unfold G
    rw [integral_const_mul, setIntegral_comp_smul_of_pos ν g B hu,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_pos hu _).ne', one_mul]
    refine setIntegral_mono_set (hg.continuousOn.integrableOn_compact hc)
      (ae_of_all _ ng) (ae_of_all _ ?_)
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hu]
    exact (mul_le_of_le_one_left (norm_nonneg x) hv).trans (by simpa [B,mem_closedBall] using hx)
  apply le_trans (b := ∫ _ in Icc (0:ℝ) 1, ∫ x in B, g x ∂ν)
  · apply integral_mono_ae hi.integral_prod_right (continuous_const.integrableOn_Icc)
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (show ∀ᵐ t : ℝ ∂volume, t ≠ 1 by simp [ae_iff])] with t ht ht'
    exact sub t ⟨ht.1,lt_of_le_of_ne ht.2 ht'⟩
  · rw [setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left zero_le_one,one_smul]

private theorem integral_le_local {g : L → ℝ} (hg : Continuous g) (ng : ∀ x, 0 ≤ g x) :
    (∫ x in closedBall 0 1, g x ∂ν) ≤ Real.sqrt (ν.real (closedBall 0 1)) * localNorm ν g := by
  let B := closedBall (0 : L) 1
  have hc : IsCompact B := isCompact_closedBall _ _
  have mem (f : L → ℝ) (hf : Continuous f) : MemLp f (ENNReal.ofReal 2) (ν.restrict B) := by
    rw [ENNReal.ofReal_ofNat,memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
    exact (hf.pow 2).continuousOn.integrableOn_compact hc
  have r := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all _ (fun _ => zero_le_one)) (ae_of_all _ ng)
    (mem (fun _ => 1) continuous_const) (mem g hg)
  simpa only [Real.rpow_two, one_pow, one_mul, setIntegral_const, smul_eq_mul, mul_one,
    localNorm, Real.sqrt_eq_rpow] using r

/-- Evaluation at zero is bounded by the local L² norms of the ordinary
derivatives of orders zero through `dim L + 1`. -/
theorem evaluation {f : L → ℝ} (hf : ContDiff ℝ ∞ f) :
    Real.sqrt (ν.real (closedBall 0 1)) * |f 0| ≤
      ∑ k ∈ Finset.range (finrank ℝ L + 2),
        localNorm ν (fun x => ‖iteratedFDeriv ℝ k f x‖) := by
  let n := finrank ℝ L
  let B := closedBall (0 : L) 1
  let g (k : ℕ) (x : L) := ‖iteratedFDeriv ℝ k f x‖
  have hc : IsCompact B := isCompact_closedBall _ _
  have hp : 0 < ν.real B :=
    ENNReal.toReal_pos (measure_closedBall_pos ν 0 one_pos).ne' hc.measure_lt_top.ne
  have hg (k : ℕ) : Continuous (g k) := (hf.continuous_iteratedFDeriv (by simp)).norm
  have hi (k : ℕ) : IntegrableOn (g k) B ν :=
    (hg k).continuousOn.integrableOn_compact hc
  obtain ⟨int,le⟩ := average_bound ν (hg (n+1)) (fun _ => norm_nonneg _)
  have bound := setIntegral_mono_on (continuousOn_const.integrableOn_compact hc)
    ((integrable_finsetSum (Finset.range (n+1)) (f := g) (fun k _ => hi k)).add int)
    hc.measurableSet (fun x hx => taylor_eval hf hx n)
  rw [setIntegral_const,smul_eq_mul, integral_add'
    (integrable_finsetSum (Finset.range (n+1)) (f := g) (fun k _ => hi k)) int,
    integral_finsetSum _ (fun k _ => hi k)] at bound
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [← mul_assoc,Real.mul_self_sqrt hp.le,Finset.mul_sum]
  apply (bound.trans (add_le_add le_rfl le)).trans
  rw [← Finset.sum_range_succ (f := fun k => ∫ x in B, g k x ∂ν)]
  exact Finset.sum_le_sum (fun k _ => integral_le_local ν (hg k) (fun _ => norm_nonneg _))

end QINilpotent.PaperI.Estimates.Heat.Energy
