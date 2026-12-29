module

public import QINilpotent.PaperI.ScaleSmall.Little
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! One use of Cauchy–Schwarz lifts sublinear growth in the second moment to any fixed finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E}

theorem power_norm (hf : AEStronglyMeasurable f μ) (k : ℕ) (hk : k ≠ 0)
    (p : ENNReal) :
    eLpNorm (fun x => ‖f x‖ ^ k) p μ = eLpNorm f (p*k) μ ^ k := by
  simpa only [Real.rpow_natCast,ENNReal.rpow_natCast,ENNReal.ofReal_natCast] using
    eLpNorm_norm_rpow (p := p) f hf (show 0 < (k:ℝ) by positivity)

theorem interpolation {k : ℕ} (hk : k ≠ 0) (h₂ : MemLp f 2 μ)
    (hb : MemLp f (2*k) μ) :
    lpNorm f (↑(k+1 : ℕ)) μ ^ (k+1) ≤ lpNorm f 2 μ * lpNorm f (2*k) μ ^ k := by
  have ha := h₂.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun x => ‖f x‖ ^ k) μ :=
    (continuous_id.pow k).comp_aestronglyMeasurable ha.norm
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    ha.norm hm
  rw [show (fun x => ‖f x‖) • (fun x => ‖f x‖ ^ k) = (fun x => ‖f x‖ ^ (k+1)) from
    funext fun x => (pow_succ' _ _).symm,power_norm ha (k+1) (by omega),one_mul,
    eLpNorm_norm f ha,power_norm ha k hk] at hh
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top h₂.eLpNorm_ne_top
    (ENNReal.pow_ne_top hb.eLpNorm_ne_top)) hh
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,toReal_eLpNorm] using ht

theorem mono [IsProbabilityMeasure μ] {p q : ENNReal} (hp : p ≤ q)
    (hf : MemLp f q μ) : lpNorm f p μ ≤ lpNorm f q μ :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)

end QINilpotent.PaperI.Scaling
