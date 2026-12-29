module

public import QINilpotent.PaperI.EstimateTime.Pairing

/-! Paper I §3, the time-letter corollary without drift. The positive
Rockland test is verified from the individual high equations. -/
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
    {X : ι → L} {u : Family e μ} {W : Raw L Ω}
    [IsProbabilityMeasure μ] [Finite ι] {q α : ℝ} (hq : 1 < q)
universe w
variable (FR : FischerRuzhansky.{w} A ν H.central (i ∘ v))

include FR hv

/-- Corollary co:time with a time letter or with the time letter omitted. -/
theorem time_letter (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (hu : Realised u W)
    (heat : High (Square μ) ν (clockField H.central.smooth (i ∘ v) u T.clock +
      laplaceField H.central.smooth (i ∘ v) u T.space))
    (powers : ∀ j ∉ T.space, T.clock ≠ some j → ∃ k : ℕ, 0 < k ∧
      High (Square μ) ν ((D H.central.smooth (i (v j))^k) u)) :
    High (Square μ) ν u := by
  classical
  let := Fintype.ofFinite (Option T.Other)
  choose p hp h using fun j : T.Other => powers j.val j.property.1 j.property.2
  have hr := T.high H p hp (Y := fun _ => i ∘ v)
    (fun j => PolyMoments.const _) (heat.raw (T.heat_realised H hu))
    (fun j => (h j).raw (power_realised H (X := i ∘ v) hu j.val (p j)))
  have ht := onD_realised H.central (i ∘ v) hu (T.system p hp).combined
  rw [(T.system p hp).self] at ht
  exact inversion A ν hq H v T.positive hv FR (T.positive_rockland ν H A v hv p hp)
    hα scale order hu (hr.weak ht)

end Heat

end QINilpotent.PaperI.Estimates
