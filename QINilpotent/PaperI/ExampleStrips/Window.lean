module

public import QINilpotent.PaperI.ExampleStrips.Leading

/-! The leading contribution is supported on one dyadic window. All earlier sufficiently narrow strips contribute exactly zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (radius radius_one)

noncomputable def width : ℝ := max 1 (2 * π / sin 1)

theorem width_one : 1 ≤ width := le_max_left _ _

namespace Pattern
variable (P : Pattern)


theorem narrow (k j : ℕ) (h : width * R k < radius j) : P.term j k = 0 := by
  have large : Threshold.Strips.Law.period R k / sin 1 < radius j := by
    refine lt_of_le_of_lt ?_ h
    rw [Threshold.Strips.Law.period,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pos k).le
  have d := P.diff k X π₂
  rw [← P.single,P.L.pair_eq _ _ d,(P.L.standard j).eq
    (P.L.retain ge _ large (P.L.projected_mode k (P.periodic k π₁))),
    (P.L.flag.M 1).symm,(P.L.flag.M 1).eq (P.L.derivative_mem d),P.full]

theorem discarded (k j : ℕ) (h : 2*radius j < R k) : P.cut j (P.F₀ k) = 0 := by
  have : radius j < R k := by linarith [radius_one j]
  rw [P.sum,map_add,P.low,P.high,ite_eq_right this.not_ge,ite_eq_right h.not_ge,add_zero]

theorem lead_eq (j k : ℕ) : P.lead j k =
    if radius j < R k ∧ R k ≤ 2*radius j then
      -(P.L.C * Waves.energyA * √(R k) * P.t k^3) else 0 := by
  rw [lead]
  by_cases h : radius j < R k
  · by_cases h' : R k ≤ 2*radius j
    · rw [ite_eq_left ⟨h,h'⟩,P.sum,map_add,P.low,P.high,ite_eq_right h.not_ge,ite_eq_left h',zero_add,
        P.second_only,mass]
      have he : R k * R k ^ (-(1/2:ℝ)) = √(R k) := by
        rw [Real.sqrt_eq_rpow,mul_comm,← Real.rpow_add_one (pos k).ne']
        norm_num
      rw [← he]
      ring
    rw [ite_eq_right (fun a => h' a.2),P.discarded _ _ (lt_of_not_ge h'),inner_zero_left,mul_zero]
  have h' : R k ≤ 2*radius j := by linarith [radius_one j]
  rw [ite_eq_right (fun a => h a.1)]
  have he : P.cut j (P.F₀ k) = P.F₀ k := by
    rw [P.sum,map_add,P.low,P.high,ite_eq_left (le_of_not_gt h),ite_eq_left h']
  rw [he,P.both,mul_zero]

end Pattern

end QINilpotent.PaperI.Examples.Strips
