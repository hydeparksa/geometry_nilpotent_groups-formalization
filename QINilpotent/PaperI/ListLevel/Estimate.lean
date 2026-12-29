module

public import QINilpotent.PaperI.ListLevel.Local

/-! The maximal principle, uniformly for finite collections of scales. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y H Z : Ω → ℝ} {a b C : ℝ} {p : ℝ≥0∞}

variable [IsProbabilityMeasure μ]

theorem Local.estimate (h : Local μ C H X Y) (m : HasMoments μ H) (x : HasMoments μ X)
    (y : HasMoments μ Y) (nn : ∀ ω, 0 ≤ H ω) (ny : ∀ ω, 0 ≤ Y ω)
    (hc : 0 ≤ C) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm H p μ ≤ p.toReal * lpNorm Y p μ +
      (1+p.toReal) * C * Real.exp 1 * lpNorm X p μ := by
  rcases hp.eq_or_lt with rfl|hp
  · have ee : 1 ≤ (1+(2 : ℝ≥0∞).toReal) * Real.exp 1 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (Real.one_le_exp_iff.mpr zero_le_one)
    apply (h.two m x nn hc).trans
    apply le_add_of_nonneg_of_le (mul_nonneg ENNReal.toReal_nonneg lpNorm_nonneg)
    refine mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hc ee
  have ha : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal (by simp) ht).mpr hp
  have ha0 : 0 < p.toReal := by linarith
  have s := stretch_pos ha0
  have L := layer_estimate m x ((m.add y).scale (stretch p.toReal)) nn
    (fun ω => mul_nonneg s.le (add_nonneg (nn ω) (ny ω))) ha
    (sq_nonneg ((1+p.toReal)*C)) (h.layers m nn ha0)
  refine absorb ha lpNorm_nonneg lpNorm_nonneg lpNorm_nonneg hc (L.trans ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow lpNorm_nonneg ?_ (sub_nonneg.mpr ha.le)) (sq_nonneg _)) (sq_nonneg _)
  have e := lp_scalar (μ := μ) p (stretch p.toReal) (fun ω => H ω + Y ω)
  rw [abs_of_pos s] at e
  exact e.le.trans (mul_le_mul_of_nonneg_left
    (lpNorm_add_le (m p ht) (by exact_mod_cast (show (1 : ℝ≥0∞) ≤ 2 by norm_num).trans hp.le))
    s.le)

theorem Local.relative (h : Local μ C H X Y) (m : HasMoments μ H) (x : HasMoments μ X)
    (y : HasMoments μ Y) (nn : ∀ ω, 0 ≤ H ω) (ny : ∀ ω, 0 ≤ Y ω)
    (hc : 0 ≤ C) (hp : 2 ≤ p) (ht : p ≠ ∞)
    (limit : lpNorm Y p μ ≤ a * lpNorm X p μ) :
    lpNorm H p μ ≤ (p.toReal * a + (1+p.toReal) * C * Real.exp 1) * lpNorm X p μ := by
  rw [add_mul,mul_assoc]
  exact (h.estimate m x y nn ny hc hp ht).trans (add_le_add
    (mul_le_mul_of_nonneg_left limit ENNReal.toReal_nonneg) le_rfl)

end QINilpotent.PaperI.Transfer
