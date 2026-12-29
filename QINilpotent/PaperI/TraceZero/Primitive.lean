module

public import QINilpotent.PaperI.TraceZero.Equation
public import QINilpotent.PaperI.ReturnWindow.Endpoint

/-! At height zero the return theorem gives an actual primitive. The spatial list spans the physical subgroup, so the resulting identity holds everywhere on it. -/
@[expose] public section
namespace QINilpotent.PaperI.Traces
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Loops
variable {Ω G L U ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {f : Flag.Frame T ι}

variable {B : Submodule ℝ U} {E : Source e S f} {κ : Type} [Fintype κ]
    {r t s : ℝ} {X : Submodule ℝ (Dual ℝ U)} {l : Dual ℝ U}

namespace Plan
variable (A : Plan E B κ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Geometry.Free.Model V E.n) (v : Basis (Option κ) ℝ V)
    (tr : E.Run F v A.list) {σ : DyadicLaw F.G}
    (b : Letters σ F.e (fun j => F.i (v j)) weights)

universe w
variable (FR : Heat.Input.{0,w}) (zero : ∀ g, E.k 0 g 2 = 0)
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

include b FR zero hν


include tr
set_option maxHeartbeats 600000 in
theorem primitive (hl : l ∈ mixed T B) :
    ∃ p : Hilbert μ, PolyMoments μ p ∧ ∀ g ∈ E.J B, S.T g p - p = E.u l g := by
  have hh := (A.zero_gain F v tr b FR zero hν).rows l hl
  rw [observe,atHeight_id] at hh
  have old := ((A.raw F v tr b).map l).cost (tr.R.first.map l)
  obtain ⟨p,hp,he⟩ := Returns.primitive hν F.H v b (tr.R.regular l).continuous
    (tr.R.row_add l) old (fun j => (tr.equations j).row_velocity l)
    (fun j => tr.centred j l) tr.R.strong tr.R.P hh
  have span : E.N ⊓ B.comap E.P ≤ Submodule.span ℝ (range A.list) :=
    A.span.trans (Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨some j,rfl⟩))
  have onto := covers v E.C (F.letter E.C E.bound v A.list) (E.over B) span
  refine ⟨p,hp,?_⟩
  intro g hg
  obtain ⟨z,rfl⟩ := onto hg
  rw [tr.rows] at he
  exact (he z).symm

end Plan

end QINilpotent.PaperI.Traces
