module

public import QINilpotent.PaperI.ThresholdMarking.Stop
public import QINilpotent.PaperI.CoarseMetric.Segments

/-! A metric ball bound controls every exponential line, including directions in higher layers. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace Pointwise ENNReal
universe u

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {α : L →ₗ[ℝ] Values V E} {w : ℝ → ℝ} (hw : Envelope w)

theorem linear_line (e : ExpChart G L) (Y : L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ∀ t ∈ Icc (0:ℝ) r, dist 1 (e.exp (t • Y)) ≤ C*r := by
  let f := fun t : ℝ => dist 1 (e.exp (t • Y))
  have hc : Continuous f :=
    continuous_const.dist (e.exp.continuous.comp (continuous_id.smul continuous_const))
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  let B := max 1 A
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨2*B,by linarith,fun r hr t ht => ?_⟩
  let n := ⌊r⌋₊+1
  have hp : r < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one r
  have hn := (zero_lt_one.trans_le hr).trans hp
  have hs : t/n ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hn.le,(div_le_one hn).mpr (ht.2.trans hp.le)⟩
  have hm : e.exp ((t/n) • Y) ∈ closedBall (1:G) B := by
    rw [mem_closedBall,dist_comm]
    exact (le_abs_self (f _)).trans ((hA _ hs).trans (le_max_right _ _))
  have hh : (1:G)⁻¹ * e.exp (t • Y) ∈ closedBall (1:G) B ^ n := by
    have hh := Set.pow_mem_pow (n := n) hm
    rw [inv_one,one_mul]
    rwa [e.nat_pow,smul_smul,mul_div_cancel₀ _ hn.ne'] at hh
  refine (Scaling.word_dist hh).trans ?_
  have hn' : (n : ℝ) ≤ 2*r := by
    simp only [n,Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (zero_le_one.trans hr)]
  exact (mul_le_mul_of_nonneg_right hn' (zero_le_one.trans hb)).trans_eq (by ring)

include hw in
theorem rows_of_metric
    (bounds : ∀ f : Dual ℝ V, ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r →
      ‖Scalar.integral e S (α.flip f) g‖ ≤ A*w r) :
    Rows e S α w := by
  intro Y f
  obtain ⟨A,ha,hA⟩ := bounds f
  obtain ⟨C,hc,hC⟩ := linear_line e Y
  refine ⟨A*C,fun r hr t ht => ?_⟩
  have he := hA (C*r) (one_le_mul_of_one_le_of_one_le hc hr) _ (hC r hr t ht)
  rw [Scalar.line] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hw.scale hr hc) ha)

end Threshold

end QINilpotent.PaperI
