module

public import QINilpotent.PaperI.ThresholdWalk.Dense

/-! A simultaneous choice of amplitudes and directions for the lower bound in th:threshold. The envelope estimate holds uniformly in all physical radii. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Walk

structure Plan (w : ℝ → ℝ) (l : ℝ) where
  a : ℕ → ℝ
  d : ℕ → Bool × Bool
  bounded : ∀ i, 0 ≤ a i ∧ a i ≤ 1
  divergent : ¬Summable a
  visits : Visits a d
  growth : ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r →
    Summable (fun i => Real.sqrt (a i / l^i) * min (l^i) r) ∧
    ∑' i, Real.sqrt (a i / l^i) * min (l^i) r ≤ K * min (w r) (Real.sqrt r)

open Selection

theorem plan {w : ℝ → ℝ} {l : ℝ} (hw : Envelope w) (hl : 1 < l)
    (div : ¬IntegrableGrowth w) : Nonempty (Plan w l) := by
  obtain ⟨a,d,ha,hv⟩ := dense (b := allowance w l) (fun _ => sq_nonneg _) (available hw hl div)
  exact ⟨a,d,fun i => ⟨(ha i).1,(ha i).2.trans (allowance_le hw hl i)⟩,
    nonsummable (fun i => (ha i).1) hv,hv,_,mul_pos (constant_pos hl) (zero_lt_one.trans hl),
    fun _ => estimate hw hl ha⟩

theorem Visits.perturb {a : ℕ → ℝ} {d : ℕ → Bool × Bool} (h : Visits a d)
    {q : ℕ → ℝ × ℝ} {c : ℝ} (hc : c ≠ 0) {b : ℝ × ℝ}
    (conv : Tendsto (fun n => q n - c • walk a d n) atTop (𝓝 b)) (x : ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => q (φ n)) atTop (𝓝 x) := by
  obtain ⟨φ,hφ,hx⟩ := h (c⁻¹ • (x-b))
  have he := (conv.comp hφ.tendsto_atTop).add (hx.const_smul c)
  simp only [Function.comp_def,sub_add_cancel,smul_inv_smul₀ hc,add_sub_cancel] at he
  exact ⟨φ,hφ,he⟩

end Walk

end Threshold

end QINilpotent.PaperI
