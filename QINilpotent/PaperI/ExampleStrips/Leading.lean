module

public import QINilpotent.PaperI.ExampleStrips.Modes

/-! The undisturbed first two harmonics give the full cubic area exactly when both are retained, and the mixed cubic coefficient when only the second is retained. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal


theorem lower_strip : Strip Waves.lower := by
  refine ⟨?_,fun x y => ?_,fun p hp => ?_⟩
  · have := Waves.smoothA
    unfold Waves.lower
    fun_prop
  · simp [Waves.lower]
  simp [Waves.lower,(Waves.flat hp).1]

theorem upper_strip : Strip Waves.upper := by
  refine ⟨?_,fun x y => ?_,fun p hp => ?_⟩
  · have := Waves.smoothB
    unfold Waves.upper
    fun_prop
  · simp [Waves.upper,(Waves.periodic₂ x).1]
  simp [Waves.upper,(Waves.flat hp).2.2.1]

theorem zero_strip : Strip (Waves.strip.field 0) :=
  Waves.strip.packet.slice (by simpa using Waves.strip.pos)

namespace Pattern
variable (P : Pattern)

noncomputable def F₀ (k : ℕ) := P.packet k (fun p => (Waves.strip.field 0 p).2)
noncomputable def J₀ (k : ℕ) := P.packet k (Waves.jac 0)
noncomputable def lead (j k : ℕ) := R k * P.t k^3 * ⟪P.cut j (P.F₀ k),P.J₀ k⟫

theorem sum (k : ℕ) :
    P.F₀ k = P.packet k Waves.lower + P.packet k Waves.upper := by
  rw [F₀,← P.add k lower_strip upper_strip]
  exact congrArg (P.packet k) (funext Waves.split)

theorem low (k j : ℕ) :
    P.cut j (P.packet k Waves.lower) =
      if R k ≤ Threshold.radius j then P.packet k Waves.lower else 0 := by
  rw [P.on_mode k j zero_lt_one (P.mode k lower_strip _),one_mul]
  intro x y t
  simp [Waves.lower,sin_add]
  ring

theorem high (k j : ℕ) :
    P.cut j (P.packet k Waves.upper) =
      if R k ≤ 2*Threshold.radius j then P.packet k Waves.upper else 0 := by
  rw [P.on_mode k j (by norm_num : (0:ℝ)<2) (P.mode k upper_strip _)]
  intro x y t
  simp [Waves.upper,mul_add,cos_add]
  ring

theorem both (k : ℕ) : ⟪P.F₀ k,P.J₀ k⟫ = 0 := by
  exact (P.weighted k zero_strip.snd zero_strip.det).trans
    (mul_eq_zero_of_right _ (Waves.full zero_strip))

theorem second_only (k : ℕ) :
    ⟪P.packet k Waves.upper,P.J₀ k⟫ = -(P.mass k * Waves.energyA) := by
  have h := P.weighted k upper_strip zero_strip.det
  change _ = _ * Waves.avg Waves.cubic at h
  rw [Waves.cubic_negative,mul_neg] at h
  exact h

end Pattern

end QINilpotent.PaperI.Examples.Strips
