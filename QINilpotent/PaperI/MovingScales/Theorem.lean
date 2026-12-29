module

public import QINilpotent.PaperI.MovingScales.Span
public import QINilpotent.PaperI.MovingProduct.Step
public import QINilpotent.PaperI.MovingProduct.Uniform

/-! Paper I §18, the uniform moving tail estimate and passage between its two iterated limits. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric Measure
open scoped NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (W : Free.Model V n)
    [MeasurableSpace W.G] [BorelSpace W.G] (μ : Measure W.G)
    [IsHaarMeasure μ] [IsInvInvariant μ] [IsMulRightInvariant μ]

open Radii

variable {W μ} {χ φ : Kernel W.e} {m d : ℕ} {R : ℕ → ℝ} {κ K : ℝ}
    {X : Fin m → V} {F : ℕ → Fin m → W.G → ℝ}
    (s : Spacing m d κ) (p : ∀ a, Bounds W μ φ X (F a) κ K)

include p s

theorem moving_tail (χ : Kernel W.e) :
    ∃ B : ℝ, ∀ a k r, width d ^ k ≤ r →
      |joint W μ χ φ X (F a) r (high d r k) - joint W μ χ φ X (F a) r (low d k)| ≤
        B * ((2:ℝ)^k)⁻¹ := by
  obtain ⟨B,hB,h⟩ := upper_constant (fee (W := W) (μ := μ) χ X K (width d))
  refine ⟨4 * (Fintype.card (Fin m) * B),fun a k r hr => span s _
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hB)) ?_ hr⟩
  exact fun jump => (p a).step χ jump h

theorem ordered_limits (hr : Tendsto R atTop atTop)
    {A C : ℝ} {B : ℕ → ℝ}
    (above : ∀ k, Tendsto (fun a =>
      joint W μ χ φ X (F a) (R a) (high d (R a) k)) atTop (𝓝 A))
    (below : ∀ k, Tendsto (fun a =>
      joint W μ χ φ X (F a) (R a) (low d k)) atTop (𝓝 (B k)))
    (last : Tendsto B atTop (𝓝 C)) :
    A = C := by
  obtain ⟨D,hD⟩ := moving_tail s p χ
  have est (k : ℕ) : |A - B k| ≤ D * ((2:ℝ)^k)⁻¹ := by
    refine le_of_tendsto ((above k).sub (below k)).abs ?_
    exact (hr.eventually (eventually_ge_atTop (width d ^ k))).mono fun a ha => hD a k _ ha
  have lim := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have done := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub last).abs (lim.const_mul D)
    (Eventually.of_forall est)
  rwa [mul_zero,abs_nonpos_iff,sub_eq_zero] at done

end QINilpotent.PaperI.Moving
