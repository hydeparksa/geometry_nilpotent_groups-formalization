module

public import QINilpotent.PaperI.MotionLog.Actual

/-! The velocity controls the first-order bound at zero separately for each moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y : ℝ → Ω → ℝ} {a b h : ℝ}
    {v : Ω → ℝ}

theorem Rate.linear_start (h : Rate μ x (fun _ => 0) v) (hv : PolyMoments μ v) :
    LinearStart (fun t p => lpNorm (x t) p μ) := by
  have hc : Allowance (fun p => lpNorm v p μ) := ⟨fun _ => lpNorm_nonneg,hv.cost⟩
  refine ⟨_,hc.add (Allowance.const 1 zero_le_one),fun p hp ht => ?_⟩
  have hl := h.quot.norm (le_trans (by norm_num) hp) ht
  have hle : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] (0:ℝ) :=
    nhdsWithin_mono _ (fun _ he => ne_of_gt he)
  have he := (hl.mono_left hle).eventually
    (gt_mem_nhds (show lpNorm v p μ < lpNorm v p μ + 1 by linarith))
  filter_upwards [he,self_mem_nhdsWithin] with t hb ht
  change 0 < t at ht
  change lpNorm (fun ω => t⁻¹ • (x t ω - 0)) p μ < _ at hb
  simp only [sub_zero] at hb
  rw [lp_scalar,abs_of_pos (inv_pos.mpr ht),inv_mul_lt_iff₀ ht,mul_comm t] at hb
  exact hb.le

theorem LinearStart.correct (hx : LinearStart (fun t p => lpNorm (x t) p μ))
    (hy : LinearStart (fun t p => lpNorm (y t) p μ)) (ha : ∀ t, HasMoments μ (x t)) :
    LinearStart (fun t p => lpNorm (fun ω => x t ω - (t/2) • y t ω) p μ) := by
  obtain ⟨K,hK,k⟩ := hx
  obtain ⟨L,hL,l⟩ := hy
  refine ⟨_,hK.add hL,fun p hp ht => ?_⟩
  filter_upwards [k _ hp ht,l _ hp ht,self_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds] with t h₁ h₂ h₃ h₄
  change 0 < t at h₃
  change t < 1 at h₄
  rw [add_mul]
  refine (lpNorm_sub_le (g := fun ω => (t/2) • y t ω) (ha _ p ht)
    (le_trans (by norm_num) hp)).trans (add_le_add h₁ ?_)
  rw [lp_scalar,abs_of_pos (by positivity : 0 < t/2)]
  exact (mul_le_of_le_one_left lpNorm_nonneg (by linarith)).trans h₂

end QINilpotent.PaperI.Scaling
