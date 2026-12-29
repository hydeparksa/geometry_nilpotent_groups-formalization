module

public import QINilpotent.PaperI.EstimateEnergy.Shear

/-! The drift may have unbounded coefficients. We spend a polynomial in
their norm and sum over all possible shifts with geometric weights.
There is no need to choose a measurable scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Drift
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {z : Ω → κ → ℝ} {W : Raw F.L Ω} {q α : ℝ} (hq : 1 < q)

noncomputable def shear (z : Ω → κ → ℝ) (W : Raw F.L Ω) : Raw F.L Ω :=
  fun n ω => (W n ω).comp (pull R F (z ω))

omit [MeasurableSpace Ω] [MeasurableSpace F.L] [BorelSpace F.L] in
theorem unshear (z : Ω → κ → ℝ) (W : Raw F.L Ω) :
    shear R F (-z) (shear R F z W) = W := by
  funext n ω
  apply ContinuousLinearMap.ext
  intro f
  simp only [shear, ContinuousLinearMap.comp_apply]
  congr 1
  ext x
  exact congrArg f ((R.equiv F (z ω)).symm_apply_apply x)

omit [MeasurableSpace F.L] [BorelSpace F.L] in
include hq in
theorem choose_shift :
    ∃ k : ℕ, ∀ w : κ → ℝ, ∃ j : ℕ, ‖R.linear F w‖ ≤ q^j ∧
      ‖R.linear F (-w)‖ ≤ q^j ∧ q^j ≤ (2+|‖w‖|)^k := by
  obtain ⟨C,d,_,b⟩ := R.bound_both F
  obtain ⟨m,hm⟩ := absorb_power C
  obtain ⟨s,hs⟩ := absorb_power q
  refine ⟨m+d+s,fun w => ?_⟩
  let x := 2+|‖w‖|
  have hx : 1 ≤ x := by unfold x; linarith [abs_nonneg ‖w‖]
  obtain ⟨i,hi,lt⟩ := exists_nat_pow_near (one_le_pow₀ (n := m+d) hx) hq
  have he : C * (1+‖w‖)^d ≤ q^(i+1) := by
    refine le_trans ?_ lt.le
    rw [pow_add]
    apply mul_le_mul (hm ‖w‖) _ (by positivity) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    unfold x
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith
  refine ⟨i+1,(b w).1.trans he,(b w).2.trans he,?_⟩
  rw [pow_succ,pow_add _ (m+d)]
  exact mul_le_mul hi (hs ‖w‖) (zero_le_one.trans hq.le) (by positivity)

omit [MeasurableSpace F.L] [BorelSpace F.L] in
include hq in
theorem scale_cost (ha : 0 < α) (d b k : ℕ) :
    ∃ l : ℕ, ∀ (x : ℝ) (j : ℕ), q^j ≤ (2+|x|)^k →
      α^j * ((q^j)^A.dim * (q^j * (q^j)^d)^b) ≤ (2+|x|)^l * (1/2:ℝ)^j := by
  obtain ⟨i,_,hi⟩ := exists_nat_pow_near (le_max_left 1 (2*α)) hq
  have ht : α ≤ q^(i+1) * (1/2:ℝ) := by linarith [le_max_right (1:ℝ) (2*α)]
  refine ⟨k*((i+1)+(A.dim+(1+d)*b)),fun x j hj => ?_⟩
  have hp := zero_lt_one.trans hq
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ht j) (by positivity)).trans
  rw [mul_pow,← pow_mul q, Nat.mul_comm (i+1),pow_mul,mul_right_comm, pow_mul _ k,
    pow_add _ (i+1),pow_add _ A.dim,pow_mul _ (1+d),pow_add _ 1,pow_one]
  gcongr

variable [IsProbabilityMeasure μ]

theorem shear_high (ha : 0 < α) (hz : PolyMoments μ z)
    (scale : ExactScale A hq α W) (high : RawHigh F.e μ (Square μ) ν W) :
    RawHigh F.e μ (Square μ) ν (shear R F z W) := by
  obtain ⟨m,hm⟩ := high
  refine ⟨m,fun K hK => ?_⟩
  obtain ⟨D,hD,lo⟩ := A.lower
  obtain ⟨d,hd⟩ := A.upper_power hq
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨b,B,hB,h⟩ := hm.bound (isCompact_closedBall (0 : F.L) (D*M))
  obtain ⟨k,hk⟩ := choose_shift R F hq
  obtain ⟨l,hl⟩ := scale_cost F A hq ha d b k
  have hp : (0:ℝ) ≤ 1/2 := by norm_num
  have ht : (1:ℝ)/2 < 1 := by norm_num
  refine ⟨b,_,(hB.geometric hp ht).mul (factor (norm_moments hz) l),?_⟩
  filter_upwards [h,ae_all_iff.mpr (hB.summable hp ht)] with ω hω sum
  intro n φ hs hc hb
  obtain ⟨j,hj,hj',lim⟩ := hk (z ω)
  have hr := one_le_pow₀ (n := j) hq.le
  have hr' := zero_lt_one.trans_le hr
  have hs' : Supported (closedBall 0 M) φ := hs.mono (by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hM x hx)
  obtain ⟨ψ,eq,supp,small⟩ := test_shift R F A (z ω) hr' φ hD
    (one_le_pow₀ hr) hs' hb (lo _ hr) (hd j) hj hj' hr
  have bound := hω (n+j) ψ supp (cancel_shift R F A ν (z ω) hr' φ hc eq)
    _ (by positivity) small
  have change : A.push hr' (asSchwartz ψ) = pull R F (z ω) (asSchwartz φ) := by
    rw [eq,A.push_inverse]
  simp only [shear,ContinuousLinearMap.comp_apply,← change]
  rw [scale n j ω,abs_mul,abs_of_pos (pow_pos ha j)]
  apply (mul_le_mul_of_nonneg_left bound (pow_pos ha j).le).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (hl _ _ lim) (abs_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((sum n).le_tsum j (fun _ _ => by positivity)) (by positivity)

end QINilpotent.PaperI.Estimates.Heat.Drift
