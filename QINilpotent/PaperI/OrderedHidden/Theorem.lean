module

public import QINilpotent.PaperI.OrderedHidden.Rays
public import QINilpotent.PaperI.PowerAdapted.Span

/-! Paper I §14, eq:hiddenpowers. Both estimates hold at the indicated
exponents on the whole subgroup over the common kernel. -/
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

theorem hidden_powers :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (Mark.second I) U) (hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ z ∈ fourth I, p z = 0),
    let T := Detection.tensor V p
    let b := h.firstMap D C I hn
    let w := fun l => errorSize V l e S θ
    ∀ (A : Diagonal T ι), radical T = T.first →
    Rates T (b.D C) (b.DOver V C T.first) w →
    HiddenPowers A (b.D C) (b.DOver V C T.first) (b.DOver V C T.common) w := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill T b w A rad rates
  have B₀ := inner_bounds (D := D) C h mom I V hn
  have sub : b.DOver V C T.common ≤ b.D C := fun _ hg => hg.1
  have onC : e.matches (b.DOver V C T.common) (FirstMap.over (avg θ) V T.common) :=
    C.exp_mem (b.over_closed V T.common)
  have rays := hidden_rays Q C h mom I V hn p kill A rad rates
  refine rates.visible A rad fun j => ⟨?_,?_⟩
  · exact (sub_length (B₀.length _) sub).intrinsic (C := C) onC (by norm_num)
      (fun Y hY => (rays j Y hY).1)
  exact (sub_length (B₀.length _) sub).intrinsic (C := C) onC (by norm_num)
    (fun Y hY => (rays j Y hY).2)

end Ordered

end QINilpotent.PaperI
