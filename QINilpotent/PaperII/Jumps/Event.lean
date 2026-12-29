module

public import QINilpotent.PaperII.Counts.Addition
public import QINilpotent.PaperII.LineArea.Sum

/-! A transverse crossing carries a time, a speed and the local
count of one window. For negative levels use the sublevel set.
This keeps the source domain bounded for both signs of the level. -/
@[expose] public section
namespace QINilpotent.PaperII.Jumps
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing Swept

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {P : Horizontal e D V} {F : G → G} {f : G → ℝ} {S : Set G}
    {v : V} {x y : G} {r s t a d : ℝ} {k l C : ℝ≥0}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {ρ : G → ℝ}
    {U W A B : Set G} {w : G} {τ : G → ℝ}

def side (f : G → ℝ) (t : ℝ) := {x | 0 < t * (f x - t)}

structure Event (P : Horizontal e D V) (v : V) (F : G → G) (f : G → ℝ) (w : G)
    (t : ℝ) (μ : Measure G) (ρ : G → ℝ) where
  x : G
  s : ℝ
  d : ℝ
  a : ℝ
  U : Set G
  W : Set G
  window : Window F U W
  fits : Fits F U W x
  place : F x = path P w v s
  level : f x = t
  trace : Trace P v F f U x d
  nonzero : d ≠ 0
  count : Constant μ F ρ U W a

variable (q : Event P v F f w t μ ρ)

noncomputable def Event.step (r : ℝ) := if 0 < t * (q.d * (r-q.s)) then q.a else 0

omit [BorelSpace G] in
theorem Event.off (n : r ≠ q.s) : ∀ᶠ u in 𝓝 r, q.step u = q.step r := by
  by_cases z : t = 0
  · exact Eventually.of_forall fun _ => by simp [Event.step,z]
  have c : Continuous (fun u => t * (q.d * (u-q.s))) := by fun_prop
  rcases lt_or_gt_of_ne (mul_ne_zero z (mul_ne_zero q.nonzero (sub_ne_zero.mpr n))) with h|h
  · filter_upwards [c.continuousAt.eventually (gt_mem_nhds h)] with u m
    simp [Event.step,h.not_gt,(show t * (q.d * (u-q.s)) < 0 from m).not_gt]
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds h)] with u m
  simp [Event.step,h,show 0 < t * (q.d * (u-q.s)) from m]

end QINilpotent.PaperII.Jumps
