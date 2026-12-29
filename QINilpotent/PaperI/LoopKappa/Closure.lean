module

public import QINilpotent.PaperI.LoopKappa.Range

/-! One common height improves all second rows. Taking the infimum of admissible heights avoids choosing any maximising row. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {U ι : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ} [Fintype ι]

namespace Kappa
variable (f : Flag.Frame T ι)

variable (B : ι → ℝ → Prop)
omit [Fintype ι]

def AtHeight (h : ℝ) := ∀ i u, h - half f i < u → B i u

theorem close {w : ℝ} (hw : w ∈ Icc (0:ℝ) (1/2))
    (base : ∀ i u, 1 ≤ u → B i u)
    (improve : ∀ i h a u, Range f i h w a u → AtHeight f B h → B i u) :
    AtHeight f B (1+w/2) := by
  let D := {h : ℝ | 1+w ≤ h ∧ AtHeight f B h}
  have top : 3/2 ∈ D :=
    ⟨by linarith [hw.2],fun i u hu => base _ _ (by linarith [(bounds f i).2])⟩
  let h := sInf D
  have low : 1+w ≤ h := le_csInf ⟨_,top⟩ (fun _ hz => hz.1)
  have bd : BddBelow D := ⟨1+w, fun _ hz => hz.1⟩
  have high : h ≤ 3/2 := csInf_le bd top
  have atH : AtHeight f B h := by
    intro i u hu
    obtain ⟨d,hd,le⟩ := exists_lt_of_csInf_lt (s := D) ⟨_,top⟩
      (show sInf D < u + half f i by change h < _; linarith)
    exact hd.2 i u (by linarith)
  have up : AtHeight f B ((h+1)/2) := by
    intro i u hu
    rcases le_or_gt 1 u with he|he
    · exact base i u he
    exact improve i h ((h-1)/2 + half f i) u
      ⟨hw.1,low,high,rfl,by linarith,he⟩ atH
  suffices hh : h = 1 + w by
    rwa [hh,show (1+w+1)/2 = 1+w/2 by ring] at up
  apply low.antisymm'
  by_contra! hlt
  have H : max (1+w) ((h+1)/2) ∈ D := by
    refine ⟨le_max_left _ _,fun i u hu => up i u ?_⟩
    exact (sub_le_sub_right (le_max_right _ _) _).trans_lt hu
  have := csInf_le bd H
  exact (not_lt_of_ge this) (max_lt hlt (by change (h+1)/2 < h; linarith [hw.1]))

end Kappa

end QINilpotent.PaperI.Loops
