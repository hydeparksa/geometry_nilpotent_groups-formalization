module

public import QINilpotent.PaperI.ExampleContact.Bounds

/-! One translated and dilated contact map. Both the map and its inverse preserve the strip on which it is placed. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis Paths Metric

structure Tile (D : Recipe) where
  R : ℝ
  scale : 1 ≤ R
  t : ℝ
  small : |t| ≤ D.time
  y : ℝ
  x : ℝ

namespace Tile
variable {D : Recipe} (a : Tile D)

theorem pos : 0 < a.R := zero_lt_one.trans_le a.scale
theorem available : |a.t| ≤ D.ε := a.small.trans D.time_le
theorem valid : |a.t| < D.δ := D.valid a.available

noncomputable def edge : H := ⟨0,a.y,0⟩

noncomputable def chart : H ≃ H where
  toFun g := Heis.scale a.R⁻¹ (a.edge⁻¹*g)
  invFun u := a.edge * Heis.scale a.R u
  left_inv g := by
    simp [scale_mul,a.pos.ne']
  right_inv u := by
    simp [scale_mul,a.pos.ne']

noncomputable def map := (a.chart.trans (D.equiv a.available a.x)).trans a.chart.symm

noncomputable def height (g : H) := (a.chart g).y
noncomputable def phase (g : H) := D.phase a.x (a.chart g)
noncomputable def increment (g : H) := Heis.scale a.R (D.shift a.t (a.phase g))

theorem height_eq (g : H) : a.height g = (g.y-a.y)/a.R := by
  change (Heis.scale a.R⁻¹ (a.edge⁻¹*g)).y = _
  simp [edge,div_eq_inv_mul,sub_eq_neg_add,mul_add]

theorem phase_y (g : H) : (a.phase g).2 = a.height g := rfl

theorem chart_smooth : Smooth a.chart :=
  (Smooth.scale _).comp (Smooth.left _)

theorem symm_smooth : Smooth a.chart.symm :=
  (Smooth.left _).comp (Smooth.scale _)

theorem smooth : Smooth a.map :=
  a.symm_smooth.comp ((D.smooth a.available a.x).comp a.chart_smooth)

theorem inverse_smooth : Smooth a.map.symm :=
  a.symm_smooth.comp ((D.inverse_smooth a.available a.x).comp a.chart_smooth)

theorem map_eq (g : H) : a.map g = g * a.increment g := by
  change a.edge * Heis.scale a.R (a.chart g * D.shift a.t (a.phase g)) = _
  rw [map_mul,← mul_assoc,show a.edge * Heis.scale a.R (a.chart g) = g from a.chart.symm_apply_apply _]
  rfl

theorem fix {g : H} (h : a.height g ∉ middle) : a.map g = g := by
  rw [a.map_eq,increment,D.still a.valid (show (a.phase g).2 ∉ middle from h),map_one,mul_one]

theorem stays (g : H) : a.height (a.map g) ∈ middle ↔ a.height g ∈ middle := by
  change (a.chart (a.chart.symm (D.equiv a.available a.x (a.chart g)))).y ∈ middle ↔ _
  rw [Equiv.apply_symm_apply,D.stays]
  rfl

end Tile

end QINilpotent.PaperI.Examples.Contact
