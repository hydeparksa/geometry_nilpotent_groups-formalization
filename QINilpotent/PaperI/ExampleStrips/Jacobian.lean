module

public import QINilpotent.PaperI.ExampleStrips.Formula

/-! The area-preserving identity turns a quadratic expression into a cubic one. Both the transverse derivative and the full area drop out. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def J (k : ℕ) := P.packet k (Waves.jac (P.t k))
noncomputable def F (k : ℕ) := P.packet k (fun p => (Waves.strip.field (P.t k) p).2)

theorem stripJ (k : ℕ) : Strip (Waves.jac (P.t k)) :=
  (Waves.strip.packet.slice (P.valid k)).det

theorem divergence (k : ℕ) :
    P.profile.velocity k X π₁ + P.profile.velocity k Y π₂ + (P.t k)^2 • P.J k = 0 := by
  rw [P.slope,P.slope,J,← P.scale k (P.stripJ k)]
  let a := (direction Waves.i (P.regular k)).row π₁
  let b := (direction Waves.j (P.regular k)).row π₂
  change P.packet k (fun p => π₁ (fderiv ℝ (P.w k) p Waves.i)) +
    P.packet k (fun p => π₂ (fderiv ℝ (P.w k) p Waves.j)) + _ = _
  rw [← P.add k a b,← P.add k (a.add b) ((P.stripJ k).scale _)]
  apply Lp.ext
  apply EventuallyEq.trans (P.packet_ae _ ((a.add b).add
    ((P.stripJ k).scale _)))
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  refine ae_of_all _ fun ω => ?_
  rw [read]
  split
  · exact Waves.trace (P.valid k) _
  rfl

theorem second (k : ℕ) :
    P.profile.displacement k π₂ = R k • P.t k • P.F k := by
  rw [P.value,F,← P.scale k (Waves.strip.packet.slice (P.valid k)).snd]
  rfl

theorem uncut (k : ℕ) : ⟪P.F k,P.J k⟫ = 0 := by
  have h := Waves.strip.packet.slice (P.valid k)
  rw [F,J,P.weighted k h.snd (P.stripJ k)]
  exact mul_eq_zero_of_right _ (Waves.full h)

theorem full (k : ℕ) : ⟪P.profile.displacement k π₁,P.profile.velocity k X π₂⟫ = 0 := by
  have hd := P.profile.hasD k X π₁
  have he := P.profile.hasD k X π₂
  have hy := P.profile.hasD k Y π₂
  have h := hd.skew he
  rw [real_inner_comm] at h
  have b := hy.skew hy
  rw [real_inner_comm] at b
  have a := congrArg (inner ℝ (P.profile.displacement k π₂)) (P.divergence k)
  simp only [inner_add_right,real_inner_smul_right,inner_zero_right] at a
  have e : ⟪P.profile.displacement k π₂,P.J k⟫ = 0 := by
    rw [P.second,real_inner_smul_left,real_inner_smul_left,P.uncut,mul_zero,mul_zero]
  rw [e,mul_zero] at a
  linarith

end Pattern

end QINilpotent.PaperI.Examples.Strips
