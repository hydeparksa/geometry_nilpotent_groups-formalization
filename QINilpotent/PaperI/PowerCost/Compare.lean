module

public import QINilpotent.PaperI.PowerCost.Telescope

/-! Two conjugation lengths give a strict gain on both leading coefficients. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ → ℝ≥0∞ → ℝ} {a b h k : ℝ}

theorem compare_gains (ha : 0 < a) (hb : 0 < b) (hf : Little f)
    (test : ∀ q : ℝ, 1 ≤ q →
      CloseAt (a+b) (fun r => f (q^b * r^(a+b))) (fun r p => (q*r)^b * g (r^a) p)) :
    Below 1 f ∧ Below 1 g := by
  have ht : CloseAt (a+b) (fun r => f (r^(a+b))) (fun r p => r^b * g (r^a) p) := by
    simpa only [Real.one_rpow,one_mul] using test 1 le_rfl
  have hq : 1 < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  have hh : CloseAt 1 (fun r p => (2:ℝ)^b * f r p) (fun r => f (2^b*r)) := by
    apply CloseAt.ray (add_pos ha hb)
    refine (ht.scale (le_trans zero_le_one hq.le)).trans ?_
    apply Below.mono (test 2 (by norm_num)).symm
    intro r hr p _ _
    dsimp only
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by linarith : 0 ≤ r),mul_assoc]
  have h := hf.gain hq hh
  refine ⟨h,Below.weighted_ray (b := b) ha (ht.symm.transfer ?_)⟩
  simpa only [mul_one] using h.reparametrise (add_pos ha hb)

end QINilpotent.PaperI.Scaling
