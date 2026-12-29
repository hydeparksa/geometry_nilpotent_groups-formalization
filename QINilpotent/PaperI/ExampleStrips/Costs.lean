module

public import QINilpotent.PaperI.ExampleStrips.Window
public import QINilpotent.PaperI.ExampleStrips.Variation

/-! The cut first difference admits an additional factor of the inverse width by differentiation along X. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

open Threshold (proj_norm radius radius_one)
open Threshold.Frequency (factor factor_pos)

namespace Pattern
variable (P : Pattern)


theorem projection (j : ℕ) (u : Hilbert P.L.μ) : ‖P.cut j u‖ ≤ ‖u‖ :=
  (proj_norm (P.L.standard j) _).trans (proj_norm _ u)

noncomputable def derivativeΔ (k : ℕ) :=
  P.packet k (Strips.slope (P.t k)) - P.packet k (Strips.slope 0)

theorem inverse (k j : ℕ) :
    R k * ‖P.cut j (P.F k - P.F₀ k)‖ ≤ factor * radius j * ‖P.derivativeΔ k‖ := by
  let M := P.L.flag.M 1
  have hd : P.L.S.HasD e X (R k • (P.F k - P.F₀ k)) (P.derivativeΔ k) := by
    rw [smul_sub]
    exact (P.hasD k (transverse_packet.slice (P.valid k)) X).sub
      (P.hasD k zero_strip.snd X)
  have he := P.L.flag.inverse P.L.strong j 1 (M.mem _) (hd.proj M)
  rw [map_smul,map_smul,norm_smul,Real.norm_of_nonneg (pos k).le] at he
  exact he.trans (mul_le_mul_of_nonneg_left (proj_norm _ _)
    (mul_nonneg factor_pos.le (zero_le_one.trans (radius_one j))))

variable {C : ℝ} (b : Bounds C)

include b in
theorem costs (k : ℕ) :
    ‖P.F₀ k‖ ≤ √(P.mass k) * C ∧ ‖P.J k‖ ≤ √(P.mass k) * C ∧
    ‖P.F k - P.F₀ k‖ ≤ √(P.mass k) * (C * P.t k) ∧
    ‖P.J k - P.J₀ k‖ ≤ √(P.mass k) * (C * P.t k) ∧
    ‖P.derivativeΔ k‖ ≤ √(P.mass k) * (C * P.t k) := by
  have hc := zero_le_one.trans b.ge
  have ht := mul_nonneg hc (P.nonneg k)
  have hb := b.bound _ (P.tiny k)
  simp only [abs_of_nonneg (P.nonneg k)] at hb
  have hz : |(0:ℝ)| < Waves.strip.δ := by simpa using Waves.strip.pos
  have h := P.valid k
  refine ⟨P.norm_bound k zero_strip.snd hc (fun p => (hb p).1),
    P.norm_bound k (P.stripJ k) hc (fun p => (hb p).2.1),?_,?_,?_⟩
  · rw [F,F₀,← P.sub k (Waves.strip.packet.slice h).snd zero_strip.snd]
    exact P.norm_bound k ((Waves.strip.packet.slice h).snd.sub zero_strip.snd) ht
      (fun p => (hb p).2.2.1)
  · rw [J,J₀,← P.sub k (P.stripJ k) (jac_packet.slice hz)]
    exact P.norm_bound k ((P.stripJ k).sub (jac_packet.slice hz)) ht (fun p => (hb p).2.2.2.1)
  rw [derivativeΔ,← P.sub k (slope_packet.slice h) (slope_packet.slice hz)]
  exact P.norm_bound k ((slope_packet.slice h).sub (slope_packet.slice hz)) ht
    (fun p => (hb p).2.2.2.2)

end Pattern

end QINilpotent.PaperI.Examples.Strips
