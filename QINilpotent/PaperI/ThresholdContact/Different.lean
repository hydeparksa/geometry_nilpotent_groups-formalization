module

public import QINilpotent.PaperI.ThresholdContact.Centre
public import QINilpotent.PaperI.ThresholdContact.Least

/-! Three sufficient tests for the lack of a common limit. Distinct limits may occur on a single sequence of cuts. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
namespace Contact
open Cuts Mark Examples.Heis Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Cocycle μ H e} {S : Action H (Hilbert μ)}
    {θ : V →ₗ[ℝ] Values V (Hilbert μ)} (h : F.Marked e S θ)
variable (identity : ∀ a : V, O.p (Mark.mean μ (θ a)) = O.p a)
    {P : ℕ → Space S} (common : Common e P)
    {z : ℕ → Values Plane (Hilbert μ)}
    (hz : ∀ j, Plain e (P j) ((initial e S e θ).original O) (z j))

include common hz

theorem of_divergence (a : V)
    (div : ¬∃ x, Tendsto (fun j => (initial e S e θ).qseq O z j a) atTop (𝓝 x)) :
    Different S θ := by
  rintro ⟨x,hx⟩
  exact div ⟨x a,hx P common z hz a⟩

theorem of_subsequences (a : V) {φ ψ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hψ : Tendsto ψ atTop atTop) {x y : ℝ} (ne : x ≠ y)
    (tx : Tendsto (fun j => (initial e S e θ).qseq O z (φ j) a) atTop (𝓝 x))
    (ty : Tendsto (fun j => (initial e S e θ).qseq O z (ψ j) a) atTop (𝓝 y)) :
    Different S θ := by
  apply of_divergence common hz a
  rintro ⟨_,conv⟩
  exact ne ((tendsto_nhds_unique tx (conv.comp hφ)).trans (tendsto_nhds_unique (conv.comp hψ) ty))

theorem of_two_limits (a : V) {P' : ℕ → Space S} (common' : Common e P')
    {z' : ℕ → Values Plane (Hilbert μ)}
    (hz' : ∀ j, Plain e (P' j) ((initial e S e θ).original O) (z' j))
    {x y : ℝ} (ne : x ≠ y)
    (tx : Tendsto (fun j => (initial e S e θ).qseq O z j a) atTop (𝓝 x))
    (ty : Tendsto (fun j => (initial e S e θ).qseq O z' j a) atTop (𝓝 y)) :
    Different S θ := by
  rintro ⟨t,ht⟩
  exact ne ((tendsto_nhds_unique tx (ht P common z hz a)).trans
    (tendsto_nhds_unique (ht P' common' z' hz' a) ty))

end Contact

end Threshold

end QINilpotent.PaperI
