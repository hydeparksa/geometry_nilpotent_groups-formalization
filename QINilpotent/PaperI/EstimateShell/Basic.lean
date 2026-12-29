module

public import QINilpotent.PaperI.EstimateRaw.Order
public import QINilpotent.PaperI.EstimateRapid.Slice

/-! One compact cut-off and its first difference determine every shell
by scaling. The first difference is supported away from the origin. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L]

noncomputable def cutoff (L : Type*) [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] : ContDiffBump (0 : L) := ⟨1,2,zero_lt_one,by norm_num⟩

theorem cutoff_one {x : L} (h : ‖x‖ ≤ 1) : cutoff L x = 1 :=
  (cutoff L).one_of_mem_closedBall (by rw [mem_closedBall,dist_zero_right]; exact h)

theorem cutoff_eventual : ∀ᶠ x in 𝓝 (0 : L), cutoff L x = 1 := by
  filter_upwards [closedBall_mem_nhds (0 : L) zero_lt_one] with x hx
  exact (cutoff L).one_of_mem_closedBall hx

noncomputable def core (e : ExpChart G L) : Kernel e :=
  ofChart (cutoff L) (cutoff L).contDiff (cutoff L).hasCompactSupport (by simp)

theorem core_apply (e : ExpChart G L) (x : L) : value (core e) x = cutoff L x :=
  value_ofChart _ _ _ _

namespace GradedScale
variable (A : GradedScale e) {q : ℝ} (hq : 1 < q)

noncomputable def shell (A : GradedScale e) {q : ℝ} (hq : 1 < q) : Kernel e :=
  ofChart (fun x => cutoff L x - cutoff L (A.act q x))
    ((cutoff L).contDiff.sub ((cutoff L).contDiff.comp (A.act q).contDiff))
    ((cutoff L).hasCompactSupport.sub ((cutoff L).hasCompactSupport.comp_homeomorph
      (A.equiv (zero_lt_one.trans hq).ne').toHomeomorph)) (by simp)

theorem shell_apply (x : L) : value (A.shell hq) x = cutoff L x - cutoff L (A.act q x) :=
  value_ofChart _ _ _ _

theorem shell_away : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ tsupport (value (A.shell hq)), ε ≤ ‖x‖ := by
  have t : Tendsto (A.act q) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (A.act q).continuous.tendsto 0
  have hh : value (A.shell hq) =ᶠ[𝓝 0] 0 := by
    filter_upwards [cutoff_eventual,t.eventually cutoff_eventual] with x hx hy
    rw [A.shell_apply hq, hx, hy, sub_self]
    rfl
  have hn := notMem_tsupport_iff_eventuallyEq.mpr hh
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)
  refine ⟨ε,hε,fun x hx => le_of_not_gt fun h => ?_⟩
  exact he (mem_ball.mpr (by rw [dist_zero_right]; exact h)) hx

noncomputable def cap (A : GradedScale e) (t : ℝ) : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  SchwartzMap.smulLeftCLM ℝ (fun x => cutoff L (A.act t x))

theorem cap_apply (f : 𝓢(L, ℝ)) (t : ℝ) (x : L) :
    A.cap t f x = cutoff L (A.act t x) * f x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (((cutoff L).hasCompactSupport.hasTemperateGrowth (cutoff L).contDiff).comp
      (A.act t).hasTemperateGrowth) _ _

theorem cap_zero (f : 𝓢(L, ℝ)) : A.cap 0 f = f := by
  ext x
  rw [A.cap_apply,A.zero,cutoff_one (by simp),one_mul]

end GradedScale

end QINilpotent.PaperI.Estimates
