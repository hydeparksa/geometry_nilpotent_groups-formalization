module

public import QINilpotent.PaperI.AuditTime.Fixed
public import QINilpotent.PaperI.EstimateDrift.Row

/-! Paper I §3, co:time for the random bracket drift. The formal adjoint reverses the minus sign of the first-order bracket term. No moment bound on the distribution itself is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling Geometry.Free
namespace Drift
variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {z : Ω → κ → ℝ}
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]
    (A : GradedScale F.e) (T : Letters ι)
    (eig : ∀ j r, A.act r (F.i (R.b j)) = r^T.weight j • F.i (R.b j))
    (wt : ∀ k, T.weight R.y = T.weight (R.i k) + T.weight (R.j k))
    {q α : ℝ} (hq : 1 < q)
universe w
variable (FR : FischerRuzhansky.{w} A ν F.H.central (F.i ∘ R.b))
    [Finite ι]

include FR eig wt

theorem time_letter_random (ty : T.clock = some R.y)
    (hz : ∀ t, PolyMoments μ (fun o => z o t))
    (hα : 0 < α) {w : Ω → 𝓢(F.L,ℝ) →L[ℝ] ℝ} {m : ℕ}
    (random : ∀ φ, AEMeasurable (fun o => w o φ) μ)
    (order : ∀ᵐ o ∂μ, OrderAt m (w o))
    (heat : ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel F.e) n o =>
      applied F.H.central (fun _ => F.i ∘ R.b) (adj T.heat) (scaled A hq α w) n o (asSchwartz φ)
      + ∑ t, z o t * scaled A hq α w n o (leftS F.H.central (pair R F t) (asSchwartz φ))))
    (powers : ∀ j ∉ T.space, j ≠ R.y → ∃ l : ℕ, 0 < l ∧
      ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel F.e) n o =>
        applied F.H.central (fun _ => F.i ∘ R.b) (adj ((FreeAlgebra.ι ℝ j)^l))
          (scaled A hq α w) n o (asSchwartz φ))) :
    ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel F.e) n o =>
      scaled A hq α w n o (asSchwartz φ)) := by
  classical
  let := Fintype.ofFinite (Option T.Other)
  have ne (j : T.Other) : j.val ≠ R.y := fun eq => j.property.2 (eq.symm ▸ ty)
  choose p hp h using fun j : T.Other => powers j.val j.property.1 (ne j)
  obtain ⟨O⟩ := T.heat_octave ν F.H A R.b eig p hp FR hq
  let Y := fun o => twisted R F (z o)
  let U := fun o => octave R F (z o) A T eig wt O
  let S := T.system p hp
  have meas := random_scale A hq (α := α) random
  have hZ := coefficients hz
  have hrow : RawHigh F.e μ (Square μ) ν
      (applied F.H.central Y (adj T.heat) (scaled A hq α w)) := by
    apply Uniform.raw_high (q := true)
    simpa only [Y,applied,ContinuousLinearMap.comp_apply,raw_row R F _ T ty] using heat
  have hpow (j : T.Other) : RawHigh F.e μ (Square μ) ν (applied F.H.central Y
      (adj ((FreeAlgebra.ι ℝ j.val)^p j)) (scaled A hq α w)) := by
    apply Uniform.raw_high (q := true)
    simpa only [Y,applied,adj_pow,adj_letter,map_pow,map_neg,onS_letter,Function.comp_apply,
      fixed R F _ (ne j)] using h j
  have res := T.high F.H p hp (Y := Y) (fields R F hZ) hrow hpow
  obtain ⟨k,g⟩ := invert_random A ν hq F.H R.b T.positive eig S.order_pos
    (Y := Y) (P := S.combined) U (fun o => S.weight.homogeneous F.H.central (Y o) A
      (twisted_weight R F (z o) A T eig wt))
    (norm_moments hZ) (rapid_pull R F z O.primitive) hα (scaled_exact A hq hα w)
    (scaled_order (m := m) A hq hα order) meas res
  exact ⟨k,Uniform.outside_of_raw (q := true) (W := scaled A hq α w)
    (fun φ n => (meas n φ).aestronglyMeasurable) g⟩

end Drift
end Heat

end QINilpotent.PaperI.Estimates
