module

public import QINilpotent.PaperI.OrderedExpansion.Cubic
public import QINilpotent.PaperI.PowerExpansion.Budget

/-! Finite expansions for the two ordered areas and the cubic term.
All identities hold on the entire space before taking random values. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Mark Scaling Areas Transfer Powers Traces Transport Loops
variable {U κ : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
    [Fintype κ] (b : Coordinates T κ)

theorem expand_right (x y z : U) : T.T x y z =
    ∑ i, ∑ j, T.T x (b.e i) (b.e j) * (b.r i y * b.r j z) := by
  rw [b.middle x y z]
  apply Finset.sum_congr rfl
  intro i _
  rw [b.last x (b.e i) z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expand_left (x y z : U) : T.T x y z =
    ∑ i, ∑ j, T.T (b.e i) (b.e j) z * (b.r i x * b.r j y) := by
  rw [b.first x y z]
  apply Finset.sum_congr rfl
  intro i _
  rw [b.middle (b.e i) y z,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem expand_three (x y z : U) : T.T x y z =
    ∑ i, ∑ j, ∑ k, T.T (b.e i) (b.e j) (b.e k) * (b.r i x * (b.r j y * b.r k z)) := by
  rw [b.first x y z]
  apply Finset.sum_congr rfl
  intro i _
  rw [expand_right b (b.e i) y z,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Ordered

end QINilpotent.PaperI
