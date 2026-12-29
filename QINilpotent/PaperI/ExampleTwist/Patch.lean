module

public import QINilpotent.PaperI.ExampleTwist.Bands
public import QINilpotent.PaperI.ExampleTwist.Profile

/-! Pasting the angle and its central correction across disjoint annuli. The correction scales quadratically. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Twist
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)
open Real Metric

noncomputable def piece (r : ℝ) (n : ℕ) (v : Plane) : Plane :=
  (θ r (size n v),R n ^ 2 * κ r (size n v))

open scoped Classical in
noncomputable def patch (r : ℝ) (v : Plane) : Plane :=
  if h : ∃ n, v ∈ band n then piece r h.choose v else 0

noncomputable def f (r : ℝ) (v : Plane) : Plane := rot (patch r v).1 v
noncomputable def k (r : ℝ) (v : Plane) : ℝ := (patch r v).2

theorem on_band {v : Plane} {n : ℕ} (h : v ∈ band n) (r : ℝ) :
    patch r v = piece r n v := by
  have he : ∃ m, v ∈ band m := ⟨n,h⟩
  rw [patch,dite_eq_left he,band_unique he.choose_spec h]

theorem off_core {v : Plane} (h : v ∉ ⋃ n, core n) (r : ℝ) : patch r v = 0 := by
  unfold patch
  split
  next b =>
    have u := outer (s := size b.choose v) (fun hv => h (mem_iUnion.mpr ⟨_,hv⟩)) r
    simp [piece,u]
  rfl

theorem local_formula (r : ℝ) (v : Plane) :
    patch r =ᶠ[𝓝 v] 0 ∨ ∃ n, v ∈ band n ∧ patch r =ᶠ[𝓝 v] piece r n := by
  by_cases h : v ∈ ⋃ n, core n
  · obtain ⟨n,hn⟩ := mem_iUnion.mp h
    have hv := core_band n hn
    refine Or.inr ⟨n,hv,?_⟩
    filter_upwards [(band_open n).mem_nhds hv] with w hw
    exact on_band hw _
  left
  filter_upwards [(finite.isClosed_iUnion core_closed).isOpen_compl.mem_nhds h] with w hw
  exact off_core hw _

theorem smooth_piece (r : ℝ) (n : ℕ) : ContDiff ℝ ∞ (piece r n) := by
  have hs : ContDiff ℝ ∞ (size n) := by unfold size ρ; fun_prop
  exact ((smooth_θ r).comp hs).prodMk (contDiff_const.mul ((smooth_κ r).comp hs))

theorem smooth_patch (r : ℝ) : ContDiff ℝ ∞ (patch r) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases local_formula r v with h|⟨n,_,h⟩
  · exact contDiffAt_const.congr_of_eventuallyEq h
  exact (smooth_piece r n).contDiffAt.congr_of_eventuallyEq h

theorem smooth_f (r : ℝ) : ContDiff ℝ ∞ (f r) := by
  have h := (smooth_patch r).fst
  unfold f rot
  fun_prop

theorem smooth_k (r : ℝ) : ContDiff ℝ ∞ (k r) := (smooth_patch r).snd

end QINilpotent.PaperI.Examples.Twist
