module

public import QINilpotent.PaperI.ThresholdCuts.Cross

/-! A zero-mean periodic vector has a bounded periodic integral. Thus every sufficiently low angular threshold retains the whole periodic summand. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold.Strips.Law
open Cuts Mark Examples.Heis
open scoped RealInnerProductSpace ENNReal
variable {R : ℕ → ℝ} (L : Law R)

variable {i : ℕ} {u : Hilbert L.μ}
open Frequency

theorem primitive_period (hu : u ∈ (L.modes i).W) :
    Function.Periodic (inc e L.S X u) (period R i) := by
  obtain ⟨hm,hp⟩ := (L.modes_mem _ _).mp hu
  let T := period R i
  change L.S.T (e.exp (T • X)) u = u at hp
  have he (t : ℝ) : L.S.T (e.exp (T • X)) (inc e L.S X u t) = inc e L.S X u t := by
    unfold inc
    rw [← (L.S.T _).intervalIntegral_comp_comm
      ((line_cont L.strong e X u).intervalIntegrable _ _)]
    simp_rw [fun s => L.swap (e.exp (T • X)) (e.exp (s • X)) u,hp]
  have hi : Step.Fixed e L.S X (inc e L.S X u T) := by
    intro t
    have hh := congrArg (inc e L.S X u) (add_comm t T)
    rw [inc_add L.strong,inc_add L.strong,he,add_comm,_root_.add_left_inj] at hh
    exact hh
  have hm' : inc e L.S X u T ∈ (L.flag.M 1).W := by
    have hh := (L.flag.M 1).mem (inc e L.S X u T)
    rwa [← Threshold.projected L.strong,(L.flag.M 1).eq hm] at hh
  have hz : inc e L.S X u T = 0 := inner_self_eq_zero.mp
    ((L.one_mem _).mp hm' _ hi)
  intro t
  change inc e L.S X u (t+T) = _
  rw [inc_add L.strong,hz,map_zero,add_zero]

variable (ge : ∀ i, 1 ≤ R i)
include ge

theorem mean_bound (hu : u ∈ (L.modes i).W) {r : ℝ} (hr : 0 < r) :
    ‖Frequency.mean L.strong e X r u‖ ≤ period R i / r * ‖u‖ := by
  have h (t) : ‖inc e L.S X u t‖ ≤ period R i * ‖u‖ := by
    obtain ⟨s,hs,eq⟩ := (L.primitive_period hu).exists_mem_Ico (period_pos ge i) t 0
    rw [zero_add] at hs
    rw [eq]
    exact (inc_norm X u s).trans
      (mul_le_mul_of_nonneg_right ((abs_of_nonneg hs.1).le.trans hs.2.le) (norm_nonneg _))
  rw [Frequency.mean_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
  refine (norm_sub_le _ _).trans ((add_le_add (h r) (h (-r))).trans ?_)
  exact le_of_eq (by field_simp; ring)

theorem retain (j : ℕ) (large : period R i / Real.sin 1 < radius j) :
    (L.modes i).W ≤ (L.standard j).W := by
  intro u hu
  let B := L.flag.band L.strong j 1
  let x := u - B.piece.P u
  have hx : x ∈ (L.modes i).W := (L.modes i).W.sub_mem hu (L.maps i _ hu)
  have he : x = 0 := by
    by_contra ht
    have upper := (real_inner_le_norm x (Frequency.mean L.strong e X (radius j) x)).trans
      (mul_le_mul_of_nonneg_left (L.mean_bound ge hx (radius_pos j)) (norm_nonneg x))
    have low : Real.sin 1 * ‖x‖^2 ≤ ⟪x,Frequency.mean L.strong e X (radius j) x⟫ :=
      B.below x (L.modes_le i hx) (B.piece.rest _)
    have hlt : period R i / radius j < Real.sin 1 := by
      rw [div_lt_iff₀ (radius_pos _),mul_comm]
      exact (div_lt_iff₀ gain).mp large
    have sq := mul_lt_mul_of_pos_right hlt (sq_pos_of_pos (norm_pos_iff.mpr ht))
    nlinarith
  have eq : B.piece.P u = u := (sub_eq_zero.mp he).symm
  exact eq ▸ L.flag.below L.strong j 1 (B.piece.mem u)

end Threshold.Strips.Law

end QINilpotent.PaperI
