module

public import QINilpotent.PaperI.PowerCost.Strict

/-! Changing the length parameter and reading off a gain on a single ray. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {f g : ℝ → ℝ≥0∞ → ℝ} {a b h k : ℝ}

theorem Cost.reparametrise (hf : Cost a f) (hb : 0 ≤ b) :
    Cost (b*a) (fun r => f (r ^ b)) := by
  obtain ⟨K,hK,hf⟩ := hf
  refine ⟨K,hK,fun r hr p hp ht => ?_⟩
  rw [Real.rpow_mul (by linarith : 0 ≤ r)]
  exact hf _ (Real.one_le_rpow hr hb) _ hp ht

theorem Below.reparametrise (hf : Below h f) (hb : 0 < b) :
    Below (b*h) (fun r => f (r ^ b)) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨b*a,mul_lt_mul_of_pos_left ha hb,hf.reparametrise hb.le⟩

theorem Below.ray (ha : 0 < a) (hf : Below a (fun r => f (r ^ a))) : Below 1 f := by
  have hh := hf.reparametrise (inv_pos.mpr ha)
  rw [inv_mul_cancel₀ ha.ne'] at hh
  refine hh.mono fun r hr p _ _ => ?_
  rw [Real.rpow_inv_rpow (by linarith : 0 ≤ r) ha.ne']

theorem Below.cancel (hf : Below (a+b) (fun r p => r ^ b * f r p)) : Below a f := by
  have hh := hf.power (-b)
  rw [add_neg_cancel_right] at hh
  refine hh.mono fun r hr p _ _ => ?_
  have h : 0 < r := by linarith
  rw [Real.rpow_neg h.le,inv_mul_cancel_left₀ (by positivity : r ^ b ≠ 0)]

theorem Below.weighted_ray (ha : 0 < a)
    (hf : Below (a+b) (fun r p => r ^ b * f (r ^ a) p)) : Below 1 f :=
  Below.ray ha (Below.cancel hf)

theorem CloseAt.ray (ha : 0 < a)
    (u : CloseAt a (fun r => f (r ^ a)) (fun r => g (r ^ a))) : CloseAt 1 f g :=
  Below.ray (f := fun r p => |f r p - g r p|) ha u

end QINilpotent.PaperI.Scaling
