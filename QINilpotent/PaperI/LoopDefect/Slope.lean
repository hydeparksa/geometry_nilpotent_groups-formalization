module

public import QINilpotent.PaperI.LoopDefect.Box

/-! A sublinear second coordinate cannot have a nonzero stationary drift on its physical arm. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers

variable {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {u : ℝ} {f : G → Hilbert μ} {X : L}

def LittleRay (e : ExpChart G L) (X : L) (w : G → ℝ≥0∞ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, w (e.exp (t • X)) 2 ≤ ε * t

theorem small_power {b : ℝ} (hb : b < 1) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, C * t^b ≤ ε * t := by
  have hh : Tendsto (fun t : ℝ => C * t^(b-1)) atTop (𝓝 0) := by
    simpa only [neg_sub,mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).const_mul C
  filter_upwards [hh.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with t ht ht'
  have hu := mul_le_mul_of_nonneg_right ht.le ht'.le
  rwa [Real.rpow_sub ht',Real.rpow_one,← mul_div_assoc,div_mul_cancel₀ _ ht'.ne'] at hu

theorem drift_zero (h : LittleRay e X (fun g p => size p (f g))) {x : Hilbert μ}
    {K : ℝ≥0∞ → ℝ} (hu : u < 1)
    (b : ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R →
      Bound (fun p => K p * R^u) (f (e.exp (t • X)) - t • x)) :
    x = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have he : 0 < ‖x‖/3 := by positivity
  obtain ⟨t,ht,hr,hb⟩ := ((h _ he).and
    ((eventually_ge_atTop (1:ℝ)).and (small_power hu (K 2) he))).exists
  have ht' : 0 < t := by linarith
  dsimp only at ht
  rw [size_two] at ht
  have ho := (b t hr t (abs_of_pos ht').le).norm.trans hb
  have h₀ := norm_sub_le (f (e.exp (t • X))) (f (e.exp (t • X)) - t • x)
  rw [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ht'] at h₀
  linarith [mul_pos ht' hp]

end QINilpotent.PaperI.Loops
