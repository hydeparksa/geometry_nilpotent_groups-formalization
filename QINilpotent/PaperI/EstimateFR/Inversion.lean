module

public import QINilpotent.PaperI.EstimateFR.Statement

/-! Paper I §3, heat inversion at any exact scale and for the normalised
dilates of a single tempered distribution of fixed finite order. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Heat
open Operator Scaling
variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]
    {q : ℝ} (hq : 1 < q) {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι κ : Type*} {W : Raw L Ω} {z : Ω → ℝ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {u : Family e μ}
    (H : Stratified e δ i c) (v : Basis ι ℝ V)
    {a : ι → ℕ} (ha : ∀ j, 0 < a j) (hv : ∀ j r, A.act r (i (v j)) = r^a j • i (v j))
    {α : ℝ}

universe w
variable {Y : κ → L} {P : Operator κ}
    (FR : FischerRuzhansky.{w} A ν H.central Y)
    (hp : PositiveRockland.{w} A ν H.central Y P d)

include ha hv FR hp

/-- Lemma le:heat. The scale ratio may be a root of two, to allow
rational weights after clearing their denominators. -/
theorem inversion (hα : 0 < α) (scale : ExactScale A hq α W) (order : FixedOrder μ W)
    (hu : Realised u W)
    (res : High (Square μ) ν (onD H.central.smooth Y μ P u)) :
    High (Square μ) ν u := by
  obtain ⟨S⟩ := solution ν H Y A FR hp
  obtain ⟨O⟩ := S.octave H.central hq
  have rh := res.raw (onD_realised H.central Y hu P)
  rw [hp.self] at rh
  exact invert A ν hq H v ha hv hp.degree (P := P) (Y := fun _ => Y) (fun _ => O)
    (fun _ => hp.homogeneous) (PolyMoments.const (0 : ℝ)) (Rapid.constant _ _)
    hα scale order hu rh

theorem inversion_scaled (hα : 0 < α) {w : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ} {m : ℕ}
    (order : ∀ᵐ ω ∂μ, OrderAt m (w ω))
    (hu : Realised u (scaled A hq α w))
    (res : High (Square μ) ν (onD H.central.smooth Y μ P u)) :
    High (Square μ) ν u :=
  inversion A ν hq H v ha hv FR hp hα (scaled_exact A hq hα w)
    (scaled_order (m := m) A hq hα order) hu res

end Heat

end QINilpotent.PaperI.Estimates
