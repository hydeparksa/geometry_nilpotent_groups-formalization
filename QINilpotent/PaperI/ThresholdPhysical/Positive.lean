module

public import QINilpotent.PaperI.ThresholdPhysical.Error

/-! The positive conclusions of Paper I, th:threshold, in the coordinates of the original velocity. The rate requires no integral condition. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark Scaling
open scoped RealInnerProductSpace Pointwise ENNReal
universe u

variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G H M : Type*} [Group G] [MetricSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    [IsTopologicalGroup H] {m : ℕ} (D : CentralFiltration d m)
    [IsTopologicalGroup G] {c : ℕ} (C : CentralFiltration e c)
    {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (O : Ordinary d V Z)
    {w : ℝ → ℝ} (hw : Envelope w)
variable [FiniteDimensional ℝ L] [IsIsometricSMul G G]

def MetricBound (e : ExpChart G L) (F : Cocycle μ G d)
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (w : ℝ → ℝ) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r →
    lpNorm (error O e F θ g) 2 μ ≤ K*w r

structure Positive (e : ExpChart G L) (S : Action G (Hilbert μ))
    (θ : L →ₗ[ℝ] Values M (Hilbert μ)) (w : ℝ → ℝ) (strong : S.Strong) : Prop where
  primitive : ∀ P : ℕ → Space S, Common e P →
    ∃! z : ℕ → Values V (Hilbert μ), ∀ j, Plain e (P j) ((initial e S d θ).original O) (z j)
  converges : IntegrableGrowth w → ∃ A : L →L[ℝ] Z, ∀ P : ℕ → Space S, Common e P →
    ∀ z, (∀ j, Plain e (P j) ((initial e S d θ).original O) (z j)) →
      Tendsto (fun j => ((initial e S d θ).qseq O z j).toContinuousLinearMap) atTop (𝓝 A)
  rate : ∀ (ι : Type) [Fintype ι] (J : Flag e S ι), Common e (J.cuts strong) ∧
    ∀ z, (∀ j, Plain e (J.cuts strong j) ((initial e S d θ).original O) (z j)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ j, ‖((initial e S d θ).qseq O z j).toContinuousLinearMap‖ ≤ K*budget w j

include D C hw in
theorem positive (h : F.Marked e S θ) (bound : MetricBound O e F θ w) :
    Positive O e S θ w h.strong := by
  let J := initial e S d θ
  have growth := marked_rows D O hw h bound
  refine ⟨fun P common => ?_,fun integral => ?_,fun ι _ A => ⟨A.common h.strong C,?_⟩⟩
  · exact J.original_primitive O h.stationary D C.smooth common (h.mc D C)
  · refine ⟨assemble (target (J.B O) O.γ e S (J.original O)),fun P common z hz => ?_⟩
    exact common_limit h.strong (J.B O) O.γ hw growth
      (fun a l => fluct_zero h.stationary _ (l.comp O.p)) integral common hz
  exact fun z hz => markrate h.strong (J.B O) O.γ hw growth A hz

end Threshold

end QINilpotent.PaperI
