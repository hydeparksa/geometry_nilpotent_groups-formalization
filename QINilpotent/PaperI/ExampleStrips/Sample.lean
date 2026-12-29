module

public import QINilpotent.PaperI.ExampleStrips.Summation
public import QINilpotent.PaperI.ExampleStrips.Gain
public import QINilpotent.PaperI.ExampleStrips.Modified

/-! Choosing the time once and for all, uniformly for the family of exponents. The resulting bound is valid at each positive integer threshold. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

structure Sample (a : ℝ) where
  P : Pattern
  ε : ℝ
  times : P.Times ε a
  z : ℕ → Values Plane (Hilbert P.L.μ)
  plain : ∀ j, Plain e (P.L.standard j) (P.change.original O) (z j)
  K : ℝ
  pos : 0 < K
  small : K * ε ≤ Waves.energyA / 2
  estimate : ∀ j, 1 ≤ j →
    |P.q (z j) X + P.L.C * Waves.energyA * ε^3 * R (centre j) ^ (1/2 - 3*a)| ≤
      K * P.L.C * ε^4 * R (centre j) ^ (1/2 - 4*a)

theorem sample {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/6) : Nonempty (Sample a) := by
  obtain ⟨C,h⟩ := bounds
  obtain ⟨L⟩ := law
  have hk := cost_pos h
  let ε := min Waves.strip.time (Waves.energyA / 2 / cost C)
  have he : 0 < ε := lt_min Waves.strip.time_pos (by have := Waves.energy_pos; positivity)
  obtain ⟨P,_,T⟩ := Pattern.build L ha ha' he (min_le_left _ _)
  obtain ⟨z,hz,_⟩ := P.primitives P.L.common
  exact ⟨⟨P,ε,T,z,hz,cost C,hk,by rw [mul_comm]; exact (le_div_iff₀ hk).mp (min_le_right _ _),
    fun _ hj => T.estimate h hj (hz _)⟩⟩

namespace Sample
variable {a : ℝ} (U : Sample a)

noncomputable def q (j : ℕ) := U.P.q (U.z j)

theorem qY (j : ℕ) : U.q j Y = 0 := U.P.standard_Y j (U.plain j)
theorem qZ (j : ℕ) : U.q j Z = 1 := U.P.on_Z _

noncomputable def c := U.P.L.C * Waves.energyA * U.ε^3

theorem positive : 0 < U.c :=
  mul_pos (mul_pos U.P.L.pos Waves.energy_pos) (pow_pos U.times.positive _)

theorem base : U.K * U.P.L.C * U.ε^4 ≤ U.c/2 := by
  have h := mul_le_mul_of_nonneg_right U.small (mul_pos U.P.L.pos (pow_pos U.times.positive 3)).le
  unfold c
  linarith

theorem sandwich {j : ℕ} (hj : 1 ≤ j) :
    U.c/2 * R (centre j) ^ (1/2 - 3*a) ≤ -(U.q j X) ∧
      -(U.q j X) ≤ 2*U.c * R (centre j) ^ (1/2 - 3*a) := by
  have hm := Real.rpow_le_rpow_of_exponent_le (ge (centre j))
    (show 1/2-4*a ≤ 1/2-3*a by linarith [U.times.lo])
  have he : |U.q j X + U.c * R (centre j) ^ (1/2 - 3*a)| ≤
      U.c/2 * R (centre j) ^ (1/2 - 3*a) :=
    (U.estimate j hj).trans (mul_le_mul U.base hm
      (Real.rpow_nonneg (Strips.pos _).le _) (by have := U.positive; positivity))
  obtain ⟨l,r⟩ := abs_le.mp he
  constructor <;> linarith

end Sample

end QINilpotent.PaperI.Examples.Strips
