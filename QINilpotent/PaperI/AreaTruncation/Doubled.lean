module

public import QINilpotent.PaperI.AreaTruncation.Partial

/-! Four square bounds for one window at height one on a doubled letter. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

open Estimates Transfer PaperII.Weak Measure
open PaperII

variable {G L : Type*} [Group G] [MetricSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G} {S : Action G (Hilbert μ)}
    {X : L} {a s : ℝ} {x y z w : Hilbert μ} {f : G → Hilbert μ}
    {p d q b : ℕ → Hilbert μ}

namespace ReturnWindow
variable (h : ReturnWindow e S X 2 1 x p d)
include h

theorem lower_bound : Squares (lower p) := by
  unfold lower
  simpa only [Real.rpow_one] using h.primitive

theorem raise_bound : Squares (raise (fun n => x - d n)) := by
  unfold raise
  simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using h.residual

theorem previous : Squares (lower (delay 0 p)) := lower_delay h.lower_bound

theorem previous_error : Squares (raise (fun n => x - delay 0 d n)) := by
  have he : delay x (fun n => x - d n) = fun n => x - delay 0 d n := by
    funext n
    cases n <;> simp [delay]
  rw [← he]
  exact raise_delay h.raise_bound h.velocity

theorem increment : Squares (lower (jump p)) := lower_jump h.lower_bound

theorem diff_increment : Squares (raise (jump d)) := raise_jump h.raise_bound h.velocity

theorem previous_all (n : ℕ) : All (delay 0 p n) := by
  cases n
  · exact All.zero
  · exact h.all _

theorem previous_diff (n : ℕ) : All (delay 0 d n) := by
  cases n
  · exact All.zero
  · exact h.diff _

theorem previous_line (n : ℕ) : HasLine e S X (delay 0 p n) (delay 0 d n) := by
  cases n
  · exact HasLine.zero
  · exact h.derivative _

theorem jump_all (n : ℕ) : All (jump p n) := (h.all n).sub (h.previous_all n)

theorem jump_diff (n : ℕ) : All (jump d n) := (h.diff n).sub (h.previous_diff n)

theorem jump_line (n : ℕ) : HasLine e S X (jump p n) (jump d n) :=
  (h.derivative n).sub (h.previous_line n)

end ReturnWindow

end QINilpotent.PaperI.Areas
