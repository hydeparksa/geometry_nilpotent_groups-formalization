module

public import QINilpotent.PaperI.ExamplePacket.Columns

/-! The unshifted first variation is monochromatic in the centre. The standard angular cut therefore retains it precisely at the predicted threshold. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open scoped RealInnerProductSpace

namespace Law
variable {P : Schedule} (L : Law P)


theorem mode (i : ℕ) (l : Dual ℝ Plane) :
    Threshold.Frequency.Mode e L.T.S Z (L.d₀ i l) (frequency i) := by
  intro t
  apply Lp.ext
  filter_upwards [L.T.translate (L.d₀_ae i l) (e.exp (t • Z)),
    L.T.translate (L.d₀_ae i l) (e.exp ((-t) • Z)),L.d₀_ae i l,
    Lp.coeFn_add (L.T.S.T (e.exp (t • Z)) (L.d₀ i l))
      (L.T.S.T (e.exp ((-t) • Z)) (L.d₀ i l)),
    Lp.coeFn_smul (2*cos (frequency i*t)) (L.d₀ i l)] with s a b c d f
  rw [d,Pi.add_apply,a,b,f,Pi.smul_apply,c,L.shift,← map_add,P.mode,map_smul]

theorem initial_mem (i : ℕ) (l : Dual ℝ Plane) :
    L.d₀ i l ∈ (L.T.flag.M 0).W := by
  rw [System.flag,Threshold.Heis.mem_zero]
  intro y hy
  have he := congrArg (inner ℝ y) (L.mode i l (π / frequency i))
  rw [inner_add_right,L.T.S.adj,L.T.S.adj,← e.neg,← e.neg,← neg_smul,← neg_smul,hy,hy,
    real_inner_smul_right,mul_div_cancel₀ _ (freq_pos i).ne',cos_pi] at he
  linarith

theorem keep (j i : ℕ) (l : Dual ℝ Plane) :
    (L.T.cuts j).P (L.d₀ i l) =
      if R i^2 ≤ 2*π*Threshold.radius j then L.d₀ i l else 0 := by
  have he : |frequency i| * Threshold.radius j = 2*π*Threshold.radius j / R i^2 := by
    rw [abs_of_pos (freq_pos i),frequency,div_mul_eq_mul_div]
  split
  next h =>
    apply L.T.flag.high L.T.strong j 0 (L.initial_mem _ _) (L.mode i l)
    rw [he,le_div_iff₀ (sq_pos_of_pos (pos _)),one_mul]
    exact h
  next h =>
    apply L.T.flag.low L.T.strong j 0 (L.initial_mem _ _) (L.mode i l)
    rw [he,div_lt_iff₀ (sq_pos_of_pos (pos _)),one_mul]
    exact lt_of_not_ge h

end Law

end QINilpotent.PaperI.Examples.Pulse
