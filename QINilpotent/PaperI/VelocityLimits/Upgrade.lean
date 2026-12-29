module

public import QINilpotent.PaperI.VelocityLimits.Hilbert

/-! Strong convergence and uniform bounds on higher moments suffice. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω E F I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f g : I → Ω → E} {h : I → Ω → F}
    {l : Filter I} {m : Filter J} {a b : Ω → E} {d : Ω → F} {p : ℝ≥0∞}
variable [IsProbabilityMeasure μ]

theorem MomentLimit.of_two (hm : ∀ᶠ i in l, HasMoments μ (f i))
    (small : Tendsto (fun i => lpNorm (f i) 2 μ) l (𝓝 0))
    (bound : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∃ M, ∀ᶠ i in l, lpNorm (f i) p μ ≤ M) :
    MomentLimit μ l f 0 := by
  refine MomentLimit.zero_iff.mpr ⟨hm,fun p _ ht => ?_⟩
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt ht
  have hn : k ≠ 0 := by intro h; simp [h] at hk
  have hp : 1 ≤ (2*k : ℝ≥0∞) := by
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (by exact_mod_cast (show 1 ≤ k by omega))
  obtain ⟨M,hM⟩ := bound _ hp (by finiteness)
  have hh := small.mul_const (M^k)
  rw [zero_mul] at hh
  refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun _ =>
    hx.trans_le lpNorm_nonneg,fun ε he => ?_⟩
  filter_upwards [hh.eventually (gt_mem_nhds (pow_pos he (k+1))),hM,hm] with i hi hb hm'
  have hu := interpolation hn (hm' 2 (by simp)) (hm' (2*k) (by finiteness))
  have hs := hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hb k)
    lpNorm_nonneg)
  exact lt_of_le_of_lt (mono (hk.le.trans (by exact_mod_cast Nat.le_succ k))
    (hm' _ (by finiteness))) (lt_of_pow_lt_pow_left₀ (k+1) he.le (hs.trans_lt hi))

theorem Approaches.of_two (ha : HasMoments μ a) (hm : ∀ᶠ i in l, HasMoments μ (f i))
    (small : Tendsto (fun i => lpNorm (fun ω => f i ω - a ω) 2 μ) l (𝓝 0))
    (bound : ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ∞ → ∃ M, ∀ᶠ i in l, lpNorm (f i) p μ ≤ M) :
    Approaches μ l f a := by
  refine ⟨ha,MomentLimit.of_two (hm.mono fun _ h => h.sub ha) small fun p hp ht => ?_⟩
  obtain ⟨M,hM⟩ := bound p hp ht
  refine ⟨M + lpNorm a p μ,?_⟩
  filter_upwards [hm,hM] with i hi hb
  exact (lpNorm_sub_le (g := a) (hi p ht) hp).trans (add_le_add_left hb _)

end QINilpotent.PaperI.Scaling
