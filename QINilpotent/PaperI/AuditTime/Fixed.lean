module

public import QINilpotent.PaperI.HeatRandom.Theorem
public import QINilpotent.PaperI.EstimateTime.System

/-! Paper I §3, co:time with a time letter or without it. The estimates are required only on the indicated cancelling tests of the differentiated random distributions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {ι : Type*} (H : Stratified e δ i c)
    (A : GradedScale e) (v : Basis ι ℝ V)
    (T : Letters ι) (hv : ∀ j r, A.act r (i (v j)) = r^T.weight j • i (v j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Finite ι] {q α : ℝ} (hq : 1 < q)
universe w
variable (FR : FischerRuzhansky.{w} A ν H.central (i ∘ v))

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [MeasurableSpace L] [BorelSpace L]
    [IsProbabilityMeasure μ] [Finite ι] in
theorem random_scale {w : Ω → 𝓢(L,ℝ) →L[ℝ] ℝ}
    (random : ∀ φ, AEMeasurable (fun o => w o φ) μ) :
    Localise.Random e μ (scaled A hq α w) := by
  intro n φ
  simp only [scaled_apply]
  exact aemeasurable_const.mul (random _)

include FR hv

theorem time_letter_random (hα : 0 < α) {w : Ω → 𝓢(L,ℝ) →L[ℝ] ℝ} {m : ℕ}
    (random : ∀ φ, AEMeasurable (fun o => w o φ) μ)
    (order : ∀ᵐ o ∂μ, OrderAt m (w o))
    (heat : ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel e) n o =>
      applied H.central (fun _ => i ∘ v) (adj T.heat) (scaled A hq α w) n o (asSchwartz φ)))
    (powers : ∀ j ∉ T.space, T.clock ≠ some j → ∃ l : ℕ, 0 < l ∧
      ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel e) n o =>
        applied H.central (fun _ => i ∘ v) (adj ((FreeAlgebra.ι ℝ j)^l))
          (scaled A hq α w) n o (asSchwartz φ))) :
    ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel e) n o =>
      scaled A hq α w n o (asSchwartz φ)) := by
  classical
  let := Fintype.ofFinite (Option T.Other)
  choose p hp h using fun j : T.Other => powers j.val j.property.1 j.property.2
  obtain ⟨O⟩ := T.heat_octave ν H A v hv p hp FR hq
  have meas := random_scale A hq (α := α) random
  have hr := T.high H p hp (Y := fun _ => i ∘ v) (ν := ν) (μ := μ) (W := scaled A hq α w)
    (fun j => PolyMoments.const _)
    (Uniform.raw_high (q := true) heat)
    (fun j => Uniform.raw_high (q := true) (h j))
  let S := T.system p hp
  obtain ⟨k,g⟩ := invert_random A ν hq H v T.positive hv S.order_pos (P := S.combined)
    (Y := fun _ => i ∘ v) (fun _ => O)
    (fun _ => S.weight.homogeneous H.central (i ∘ v) A hv)
    (PolyMoments.const (0 : ℝ)) (Rapid.constant _ _) hα (scaled_exact A hq hα w)
    (scaled_order (m := m) A hq hα order) meas hr
  exact ⟨k,Uniform.outside_of_raw (q := true) (W := scaled A hq α w)
    (fun φ n => (meas n φ).aestronglyMeasurable) g⟩

end Heat

end QINilpotent.PaperI.Estimates
