module

public import QINilpotent.PaperI.HeatRandom.Invert
public import QINilpotent.PaperI.AuditUniform.Theorem

/-! Paper I §3. Heat inversion for weakly measurable tempered distributions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module Set
open MeasureTheory Measure PaperII PaperII.Weak Filter Topology Metric
open scoped SchwartzMap
open Heat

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

/-- Lemma le:heat with the supremum over tests outside the moment norm.
The random distribution need only be measurable on each Schwartz function.
No finite moment is required of its almost surely finite order bound. -/
theorem inversion_random (hα : 0 < α) {w : Ω → 𝓢(L, ℝ) →L[ℝ] ℝ} {m : ℕ}
    (random : ∀ φ, AEMeasurable (fun o => w o φ) μ)
    (order : ∀ᵐ ω ∂μ, OrderAt m (w ω))
    (res : ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel e) n o =>
      applied H.central (fun _ => Y) (adj P) (scaled A hq α w) n o (asSchwartz φ))) :
    ∃ k, Uniform.Outside μ true ν k (fun (φ : Kernel e) n o =>
      scaled A hq α w n o (asSchwartz φ)) := by
  obtain ⟨S⟩ := solution ν H Y A FR hp
  obtain ⟨O⟩ := S.octave H.central hq
  have meas : Localise.Random e μ (scaled A hq α w) := by
    intro n φ
    simp only [scaled_apply]
    exact aemeasurable_const.mul (random _)
  rw [hp.self] at res
  have rh := Uniform.raw_high (q := true) (e := e)
    (W := applied H.central (fun _ => Y) P (scaled A hq α w)) res
  obtain ⟨k,g⟩ := invert_random A ν hq H v ha hv hp.degree (P := P)
    (Y := fun _ => Y) (fun _ => O) (fun _ => hp.homogeneous)
    (PolyMoments.const (0 : ℝ)) (Rapid.constant _ _) hα (scaled_exact A hq hα w)
    (scaled_order (m := m) A hq hα order) meas rh
  exact ⟨k,Uniform.outside_of_raw (q := true) (W := scaled A hq α w)
    (fun φ n => (meas n φ).aestronglyMeasurable) g⟩

end Heat

end QINilpotent.PaperI.Estimates
