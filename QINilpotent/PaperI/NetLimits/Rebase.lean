module

public import QINilpotent.PaperI.NetLimits.Limits

/-! Rebasing a word quasi-isometry leaves all three constants unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G H : Type*} [Group G] [Group H] {B : Set G} {R : Set H} {K : ℕ} {f : G → H}

def rebased (f : G → H) (b x : G) := (f b)⁻¹ * f (b*x)

theorem rebased_diff (f : G → H) (b x y : G) :
    (rebased f b x)⁻¹ * rebased f b y = (f (b*x))⁻¹ * f (b*y) := by
  simp [rebased,mul_assoc]

theorem rebased_qi (h : WordQI B R K f) (b : G) : WordQI B R K (rebased f b) := by
  constructor
  · simp [rebased]
  · intro x y n hh
    rw [rebased_diff]
    apply h.upper
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hh
  · intro x y n hh
    rw [rebased_diff] at hh
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using h.lower _ _ n hh
  · intro y
    obtain ⟨x,hx⟩ := h.onto (f b * y)
    refine ⟨b⁻¹ * x,?_⟩
    simpa only [rebased,mul_inv_rev,mul_assoc,mul_inv_cancel_left] using hx

end QINilpotent.PaperI.Geometry
