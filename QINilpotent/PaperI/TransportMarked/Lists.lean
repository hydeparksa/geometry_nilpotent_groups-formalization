module

public import QINilpotent.PaperI.TransportInner.Theorem
public import QINilpotent.PaperI.TransportShort.Theorem
public import QINilpotent.PaperI.LoopStrict.Theorem

/-! The marked inner system provides all finite free lists used in the proof of Lemma equal. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

open Loops

universe u
variable {Ω L : Type u} {G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [IsProbabilityMeasure μ]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} {D : CentralFiltration d m} (Q : Split D) {c : ℕ} (C : CentralFiltration e c)
    (h : F.Marked e S θ) (mom : ∀ t, PolyMoments μ (rep (θ t)))
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

include Q C h mom

theorem marked_lists :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_hn : Attains I θ)
      (p : Dual ℝ M) (_kill : ∀ a ∈ fourth I, p a = 0),
      InnerLists C S (FirstMap.inner (avg θ) I) (V.p.comp (avg θ)) (tensor V p)
        (scalar e S (eta V.p θ)) (c+m+1) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V hn p kill
  have bounds := inner_bounds (D := D) C h mom I V hn
  refine ⟨by omega,by omega,fun l Y _ => bounds.raw l Y,?_⟩
  intro α inst X hx W v r
  exact Loops.free_system Q C h mom W v X (by omega) (by omega) I V hn p kill hx

end QINilpotent.PaperI.Transport
