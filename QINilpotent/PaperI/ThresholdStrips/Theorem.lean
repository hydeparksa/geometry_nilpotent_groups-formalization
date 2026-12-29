module

public import QINilpotent.PaperI.ThresholdStrips.Integrate
public import QINilpotent.PaperI.ThresholdStrips.Koopman

/-! An ergodic strip law for arbitrary widths with summable inverse square roots. The base is a single irrational rotation and the phase space is an orbit closure. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure Filter Topology PaperII PaperII.Weak


namespace Threshold.Strips
open Cuts Mark Examples.Heis
open scoped ENNReal NNReal

noncomputable def Stack.sample {R : ℕ → ℝ} (P : Stack R) : Law R where
  Ω := P.Ω
  μ := P.measure
  S := P.S
  shift := P.shift
  mp := P.mp
  one := P.one
  mul := P.mul
  plane := P.plane
  acts := P.acts
  strong := P.strong
  stationary := P.stationary
  k := P.k
  y := P.y
  x := P.x
  measurable_k := P.k_measurable
  measurable_y := P.y_measurable
  measurable_x := P.x_measurable
  here p := P.here p.2
  same := P.within
  C := P.W.C
  pos := P.W.hC
  law := P.integrate
  ι := P.reflect
  preserve := P.preserve
  invol := P.invol
  reverse := P.reverse
  ik _ := rfl
  iy _ := rfl
  ix p := Phase.reverse R _ p.1

theorem exists_law (R : ℕ → ℝ) (ge : ∀ i, 1 ≤ R i)
    (hs : Summable fun i => (R i)^(-(1/2:ℝ))) : Nonempty (Law R) := by
  obtain ⟨P⟩ := stack ge hs
  exact ⟨P.sample⟩

end Threshold.Strips

end QINilpotent.PaperI
