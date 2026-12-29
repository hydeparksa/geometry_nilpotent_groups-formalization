module

public import QINilpotent.PaperI.ExampleStrips.Arithmetic

/-! Scale-dependent times and uniform comparisons amongst all contributing strips. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (radius radius_one)

theorem one_width : 1 ≤ 2*width := by linarith [width_one]
theorem width_pos : 0 < width := zero_lt_one.trans_le width_one

namespace Pattern
variable (P : Pattern)


structure Times (ε a : ℝ) : Prop where
  positive : 0 < ε
  lo : 0 ≤ a
  hi : a ≤ 1/6
  eq : ∀ i, P.t i = ε * R i ^ (-a)

theorem build (L : Law R) {a ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/6)
    (he : 0 < ε) (hs : ε ≤ Waves.strip.time) :
    ∃ P : Pattern, P.L.C = L.C ∧ P.Times ε a := by
  let t (i : ℕ) := ε * R i ^ (-a)
  have hp (i) : 0 ≤ t i := mul_nonneg he.le (Real.rpow_nonneg (pos _).le _)
  have hb (i) : t i ≤ Waves.strip.time :=
    (mul_le_of_le_one_right he.le (Real.rpow_le_one_of_one_le_of_nonpos (ge i) (neg_nonpos.mpr ha))).trans hs
  exact ⟨⟨L,t,hp,hb⟩,rfl,he,ha,ha',fun _ => rfl⟩

variable {P} {a ε : ℝ} (T : P.Times ε a)

include T in
theorem Times.compare {j : ℕ} (hj : 1 ≤ j) {i : ℕ} (hi : radius j ≤ width*R i) :
    P.t i ≤ 2*width*P.t (centre j) := by
  have he : R (centre j) ≤ 2*width*R i := by
    rw [radius_eq hj] at hi
    linarith [(at_centre j hj).2]
  have hw := width_pos
  have h : R i ^ (-a) ≤ (2*width) * R (centre j) ^ (-a) := by
    have hu := Real.rpow_le_rpow (pos _).le he T.lo
    rw [Real.mul_rpow (by positivity) (pos _).le] at hu
    rw [Real.rpow_neg (pos _).le,Real.rpow_neg (pos _).le,
      ← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos (pos _) _),inv_mul_le_iff₀
        (Real.rpow_pos_of_pos (pos _) _),mul_comm]
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (pos _).le _))
    exact Real.rpow_le_self_of_one_le one_width (by linarith [T.hi])
  rw [T.eq,T.eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h T.positive.le

include T in
theorem Times.power (i n : ℕ) :
    √(R i) * P.t i ^ n = ε^n * R i ^ (1/2 - (n:ℝ) * a) := by
  rw [T.eq,mul_pow,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (pos i).le,
    mul_left_comm,← Real.rpow_add (pos i)]
  ring_nf

end Pattern

end QINilpotent.PaperI.Examples.Strips
