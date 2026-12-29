module

public import QINilpotent.PaperI.ThresholdPhysical.Positive
public import QINilpotent.PaperI.RegularHull.Stationary

/-! Paper I §20, positive half of th:threshold for a regular ergodic hull. The hypothesis measures the original logarithmic increment in the chosen ordinary quotient. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark Scaling
open scoped RealInnerProductSpace Pointwise ENNReal
universe u

variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G H M : Type*} [Group G] [MetricSpace G] [Group H] [MetricSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
    [IsTopologicalGroup G] {c : ℕ} (C : CentralFiltration e c)
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (O : Ordinary d V Z)
    {w : ℝ → ℝ} (hw : Envelope w)
variable [FiniteDimensional ℝ L] [IsIsometricSMul G G]
variable [IsIsometricSMul H H] (u : Subdivision G) (v : Subdivision H)
    (T : Hull.RegularHull μ e d)

include D C u v

theorem th_threshold :
    ∃ θ : L →ₗ[ℝ] Values M (Hilbert μ), (∀ a, (fun ω => T.jet ω a) =ᵐ[μ] rep (θ a)) ∧
      ∀ (O : Ordinary d V Z) (w : ℝ → ℝ), Envelope w →
        (∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r →
          lpNorm (fun ω => O.p (T.log g ω) - O.p (Mark.mean μ (θ (e.exp.symm g)))) 2 μ ≤ K*w r) →
        Positive O e T.shift.koopman θ w T.strong := by
  obtain ⟨θ,jet,h,_⟩ := T.marked v D C u
  exact ⟨θ,jet,fun O _ hw bound => positive D C O hw h bound⟩

end Threshold

end QINilpotent.PaperI
