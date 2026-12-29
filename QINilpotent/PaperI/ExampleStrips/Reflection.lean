module

public import QINilpotent.PaperI.ExampleStrips.Rows

/-! The two entries for the vertical horizontal generator have opposite parity. Reflection is well defined modulo a period. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

theorem reverse {f : Plane → ℝ} (k : ℕ) (h : Strip f) {c : ℝ}
    (parity : ∀ x y, f (π-x,y) = c * f (x,y)) :
    ⇑(P.packet k f) ∘ P.L.ι =ᵐ[P.L.μ] fun ω => c * P.packet k f ω := by
  filter_upwards [P.L.preserve.quasiMeasurePreserving.ae_eq_comp (P.packet_ae k h),
    P.packet_ae k h] with ω hb ha
  obtain ⟨n,hn⟩ := P.L.ix ω
  rw [hb,ha]
  simp only [Function.comp_apply,read,phase,P.L.ik,P.L.iy,hn,← zsmul_eq_mul]
  have hp (y : ℝ) : Function.Periodic (fun x => f (x,y)) (2*π) := fun x => h.period x y
  have he (y : ℝ) : f (π-P.L.x ω+n • (2*π),y) = c * f (P.L.x ω,y) :=
    ((hp y).zsmul n (π-P.L.x ω)).trans (parity _ _)
  split <;> simp only [he,mul_zero]

theorem odd (k : ℕ) :
    ⇑(P.profile.displacement k π₁) ∘ P.L.ι =ᵐ[P.L.μ] -⇑(P.profile.displacement k π₁) := by
  rw [P.value,← P.scale k ((P.regular k).row π₁)]
  have hh (x y : ℝ) : R k * (P.w k (π-x,y)).1 = (-1:ℝ) * (R k * (P.w k (x,y)).1) := by
    simp [w,(Waves.reflect _ _ _).1]
  simpa only [neg_one_mul,Pi.neg_def] using!
    P.reverse k ((P.regular k).fst.scale (R k)) hh

theorem even (k : ℕ) :
    ⇑(P.profile.velocity k Y π₂) ∘ P.L.ι =ᵐ[P.L.μ] ⇑(P.profile.velocity k Y π₂) := by
  rw [P.slope]
  have hh (x y : ℝ) : (fderiv ℝ (P.w k) (π-x,y) Waves.j).2 =
      (1:ℝ) * (fderiv ℝ (P.w k) (x,y) Waves.j).2 := by
    rw [one_mul]
    exact Waves.reflect_vertical (P.valid k) _ _
  simpa only [one_mul] using!
    P.reverse k (direction Waves.j (P.regular k)).snd hh

end Pattern

end QINilpotent.PaperI.Examples.Strips
