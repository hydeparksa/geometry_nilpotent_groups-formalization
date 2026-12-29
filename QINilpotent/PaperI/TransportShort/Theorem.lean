module

public import QINilpotent.PaperI.TransportShort.Marked
public import QINilpotent.PaperI.CentredGauge.Actual

/-! Paper I, Lemma short. Every nonzero row in the annihilator of the common kernel is excluded on the physical subgroup in a least realisation. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Traces

universe u

variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)} {F : Cocycle μ G d}
    {m : ℕ} (D : CentralFiltration d m) {c : ℕ} (C : CentralFiltration e c)
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

variable {Z : Change e S d} (h : F.Marked e S Z.θ)
    (mom : ∀ X, PolyMoments μ (rep (Z.θ X)))

include C h mom

omit [FiniteDimensional ℝ U] in
theorem realised_minimal :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U),
      F.Least e S I.toSubmodule → Cocycle.Realising I.toSubmodule Z →
      Minimal e S (V.act (avg Z.ψ)) (eta V.p Z.ψ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V least hz l fixed p hp der
  have inv : actionRange (avg Z.ψ) V ≤ LinearMap.ker l := by
    refine iSup_le fun X => ?_
    rintro _ ⟨v,rfl⟩
    exact LinearMap.congr_fun (fixed X) v
  exact h.minimality D C mom (hz.gauge h) (hz.twisted D h) hz.attained least hp.poly
    I rfl V l ((Submodule.mem_dualAnnihilator _).mpr fun _ hx => inv hx) der

theorem le_short :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (_least : F.Least e S I.toSubmodule)
      (hz : Cocycle.Realising I.toSubmodule Z) (q : Dual ℝ M), Reading I q (avg Z.ψ) →
      Short (tensor V q) (V.act (avg Z.ψ)) S ((hz.firstMap D C h I rfl).DOver V C)
        (scalar e S (eta V.p Z.ψ)) (fun l => errorSize V l e S Z.ψ) := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  let _ : LieModule.IsNilpotent M M := nilpotence D
  intro _ _ I V least hz q hq
  obtain ⟨Q⟩ := split_exists D
  have m := h.after_moments D C mom (hz.gauge h) (hz.twisted D h)
  exact marked_short D C (hz.changed D h Q) m I V ((Cocycle.concentrated_iff D I).mp hz.attained)
    q hq (realised_minimal D C h mom I V least hz)

end QINilpotent.PaperI.Transport
