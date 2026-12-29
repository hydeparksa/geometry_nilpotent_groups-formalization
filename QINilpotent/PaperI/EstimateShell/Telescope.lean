module

public import QINilpotent.PaperI.EstimateShell.Basic

/-! A decomposition converging in the Schwartz topology. No moment
correction is needed here, since the right derivatives are taken after
truncation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]
namespace GradedScale
variable (A : GradedScale e) {q : ℝ} (hq : 1 < q)

include hq in
theorem cap_limit (f : 𝓢(L, ℝ)) : Tendsto (fun j : ℕ => A.cap ((q^j)⁻¹) f) atTop (𝓝 f) := by
  let p := fun x : ℝ × L => cutoff L (A.act x.1 x.2)
  have hp : Function.HasTemperateGrowth p :=
    ((cutoff L).hasCompactSupport.hasTemperateGrowth (cutoff L).contDiff).comp
      (polynomial_temperate A.polynomial)
  let t := (Rapid.compact (fun _ : Unit => 0) (cutoff ℝ).hasCompactSupport
    (cutoff ℝ).contDiff).tensor (Rapid.unit f)
  let g := SchwartzMap.smulLeftCLM ℝ p (t.schwartz ())
  have eq (s : ℝ) (hs : cutoff ℝ s = 1) : sliceMap g s = A.cap s f := by
    ext x
    rw [slice_apply,cap_apply]
    unfold g
    rw [SchwartzMap.smulLeftCLM_apply_apply hp,smul_eq_mul]
    change p _ * (cutoff ℝ s * f x) = _
    rw [hs,one_mul]
  have lim : Tendsto (fun j : ℕ => (q^j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hq)
  have k := ((slice_continuous g).tendsto 0).comp lim
  rw [eq 0 (cutoff_one (by simp)),cap_zero] at k
  exact k.congr' ((lim.eventually cutoff_eventual).mono fun _ h => eq _ h)

noncomputable def piece (A : GradedScale e) {q : ℝ} (hq : 1 < q) (j : ℕ) (f : 𝓢(L, ℝ)) :
    Kernel e :=
  timesTest (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) j)) f).smooth'
    (if j = 0 then core e else A.shell hq)

theorem piece_apply (j : ℕ) (f : 𝓢(L, ℝ)) (x : L) :
    value (A.piece hq j f) x = (q^j)^A.dim * f (A.act (q^j) x) *
      value (if j = 0 then core e else A.shell hq) x := by
  unfold piece
  rw [timesTest_value]
  exact congrArg (fun r => r * value (if j = 0 then core e else A.shell hq) x)
    (A.push_inv (pow_pos (zero_lt_one.trans hq) j) f x)

theorem piece_push (j : ℕ) (f : 𝓢(L, ℝ)) (x : L) :
    A.push (pow_pos (zero_lt_one.trans hq) j) (asSchwartz (A.piece hq j f)) x =
      f x * value (if j = 0 then core e else A.shell hq) (A.act (q^j)⁻¹ x) := by
  have h := pow_pos (zero_lt_one.trans hq) j
  rw [push_apply,asSchwartz_apply,A.piece_apply hq, A.inverse h.ne',mul_assoc,
    inv_mul_cancel_left₀ (pow_pos h _).ne']

theorem telescope (N : ℕ) (f : 𝓢(L, ℝ)) :
    (∑ j ∈ Finset.range (N+1),
      A.push (pow_pos (zero_lt_one.trans hq) j) (asSchwartz (A.piece hq j f))) =
      A.cap (q^N)⁻¹ f := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one]
    ext x
    rw [piece_push,cap_apply,ite_eq_left rfl,core_apply,mul_comm]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    ext x
    simp only [add_apply,cap_apply,piece_push,ite_eq_right (Nat.succ_ne_zero N),shell_apply]
    have eq : q * (q^(N+1))⁻¹ = (q^N)⁻¹ := by
      rw [pow_succ,mul_inv,mul_left_comm,mul_inv_cancel₀ (zero_lt_one.trans hq).ne',mul_one]
    rw [← A.mul,eq]
    ring

end GradedScale

end QINilpotent.PaperI.Estimates
