module

public import QINilpotent.PaperI.OrderedPhysical.Realise

/-! Paper I §13, th:diag. The scalar normal form for an attained
ideal follows from the trace powers and the transport conclusion of §12.
The ambient image condition passes from the radical to the first kernel
by the second conclusion. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric Estimates


namespace Ordered
open Cuts Mark Detection Scaling Areas Transfer Powers Traces Transport Geometry
open scoped Classical
universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {B : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : B.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

include Q C h mom

theorem th_diag :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0),
    let T := Detection.tensor V p
    let b := h.firstMap D C I hn
    ∀ (F : Transport.Frame T ι), Reduced T →
    Rates T (b.D C) (b.DOver V C (radical T)) (fun l => errorSize V l e S θ) →
    NoPrimitive e S (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) T F.d
      (fun l => Scalar.integral e S ((eta V.p θ).flip l)) →
    Nonempty (Diagonal T ι) ∧ radical T = T.first := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V hn p kill T b F red rates ex
  have B₀ := inner_bounds (D := D) C h mom I V hn
  let k := c+m+1
  obtain ⟨data,inside,mark⟩ := choose_data (k := k) C (by unfold k; omega)
    (by unfold k; omega) F red (b.exp_mem C) (C.exp_mem (b.over_closed V (radical T)))
    (b.marking_onto V) B₀.raw rates ex
  have step : m ≤ k := by unfold k; omega
  exact data.form
    (realise Q C h mom step Bool I V hn p kill F data inside mark)
    (realise Q C h mom step (LocalIndex F) I V hn p kill F data inside mark)
    (fun r => realise Q C h mom step (PureIndex r) I V hn p kill F data inside mark)

end Ordered

end QINilpotent.PaperI
