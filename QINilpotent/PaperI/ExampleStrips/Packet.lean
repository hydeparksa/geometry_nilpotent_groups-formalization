module

public import QINilpotent.PaperI.ExampleStrips.Profile

/-! A scalar packet supported on one type. Its Hilbert norm uses the square root of the type probability. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

variable {f g : Plane → ℝ} {k : ℕ}

noncomputable def mass (k : ℕ) := P.L.C * R k ^ (-(1/2:ℝ))

theorem mass_pos (k : ℕ) : 0 < P.mass k :=
  mul_pos P.L.pos (Real.rpow_pos_of_pos (pos _) _)

noncomputable def packet (k : ℕ) (f : Plane → ℝ) : Hilbert P.L.μ :=
  scalar P.L.μ (P.read k f)

theorem signal (k : ℕ) (h : Strip f) : Signal (P.read k f) :=
  ⟨P.read_meas _ h.smooth.continuous,P.read_bound _ h⟩

theorem packet_ae (k : ℕ) (h : Strip f) : ⇑(P.packet k f) =ᵐ[P.L.μ] P.read k f :=
  (P.signal k h).rep _

theorem weighted (k : ℕ) (h : Strip f) (w : Strip g) :
    ⟪P.packet k f,P.packet k g⟫ = P.mass k * Waves.avg (fun p => f p * g p) := by
  let s := {ω | P.L.k ω = k}
  have hs : MeasurableSet s := measurableSet_eq_fun P.L.measurable_k measurable_const
  have eq : (fun ω => P.read k f ω * P.read k g ω) =
      s.indicator (fun ω => f (P.L.x ω,P.L.y ω / R k) * g (P.L.x ω,P.L.y ω / R k)) := by
    funext ω
    by_cases hk : P.L.k ω = k <;> simp [s,hk,read,phase]
  have hc : Continuous (fun p => f p*g p) := h.smooth.continuous.mul w.smooth.continuous
  rw [scalar_inner (P.packet_ae _ h) (P.packet_ae _ w),eq,integral_indicator hs,
    Waves.avg_outer hc]
  exact P.L.law k _ hc

theorem norm_bound (k : ℕ) (h : Strip f) {c : ℝ} (hc : 0 ≤ c) (hb : ∀ p, |f p| ≤ c) :
    ‖P.packet k f‖ ≤ √(P.mass k) * c := by
  have h₀ := P.mass_pos k
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← real_inner_self_eq_norm_sq,P.weighted k h h,mul_pow,Real.sq_sqrt h₀.le]
  refine mul_le_mul_of_nonneg_left ?_ h₀.le
  conv_rhs => rw [← Waves.avg_const (c^2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono (Waves.integrable (h.smooth.continuous.mul h.smooth.continuous))
    (Waves.integrable continuous_const) ?_
  intro p
  simpa only [sq,sq_abs] using (sq_le_sq.mpr ((hb p).trans (le_abs_self c)))

end Pattern

end QINilpotent.PaperI.Examples.Strips
