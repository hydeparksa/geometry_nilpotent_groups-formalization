module

public import QINilpotent.PaperI.ExampleStrips.Window

/-! Locating the unique active width at every positive integer threshold. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (radius radius_one)

abbrev centre (j : ℕ) := Nat.log 2 j

theorem doubling (i : ℕ) : 2 * R i < R (i+1) := by
  unfold R
  rw [pow_succ _ (i+1)]
  linarith [alpha_pos]

theorem increasing : StrictMono R :=
  strictMono_nat_of_lt_succ (fun i => by linarith [doubling i,pos i])

theorem at_centre (j : ℕ) (hj : 1 ≤ j) :
    (j : ℝ) < R (centre j) ∧ R (centre j) ≤ 2*(j : ℝ) := by
  have hh : (2:ℝ)^(centre j) ≤ j := by
    exact_mod_cast Nat.pow_log_le_self 2 (show j ≠ 0 from Nat.ne_of_gt hj)
  have he : (j:ℝ)+1 ≤ (2:ℝ)^(centre j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1<2) j
  unfold R
  rw [pow_succ] at he ⊢
  constructor <;> linarith [alpha_lt,alpha_pos]

theorem radius_eq {j : ℕ} (hj : 1 ≤ j) : radius j = (j:ℝ) :=
  max_eq_right (by exact_mod_cast hj)

theorem index (i j : ℕ) (hj : 1 ≤ j) :
    radius j < R i ∧ R i ≤ 2*radius j ↔ i = centre j := by
  rw [radius_eq hj]
  obtain ⟨hb,ha⟩ := at_centre j hj
  refine ⟨fun ⟨h,h'⟩ => ?_,by rintro rfl; exact ⟨hb,ha⟩⟩
  rcases lt_trichotomy i (centre j) with lt|eq|gt
  · linarith [increasing.monotone (show i + 1 ≤ centre j from lt),doubling i]
  · exact eq
  linarith [increasing.monotone (show centre j + 1 ≤ i from gt),doubling (centre j)]

theorem widths_tend : Tendsto (fun j => R (centre j)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with j hj using (at_centre j hj).1.le

namespace Pattern
variable (P : Pattern)


theorem lead_sum (j n : ℕ) (hj : 1 ≤ j) (hn : centre j < n) :
    ∑ i ∈ Finset.range n, P.lead j i =
    -(P.L.C * Waves.energyA * √(R (centre j)) * P.t (centre j)^3) := by
  simp only [P.lead_eq,index _ _ hj,Finset.sum_ite_eq',Finset.mem_range,hn,ite_true]

end Pattern

end QINilpotent.PaperI.Examples.Strips
