module

public import QINilpotent.PaperI.TraceCloser.High
public import QINilpotent.PaperI.TraceCloser.Old

/-! Paper I §11, eq:kclose. The strict improvement below five quarters holds simultaneously on all the chosen spatial markings. -/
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
variable (z : Schedule (regularCost T E.D (costs E.u)))
variable [Fintype ι] [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    [MeasurableSpace F.L] [BorelSpace F.L] [MeasurableSpace F.G] [BorelSpace F.G]
    {ν : Measure F.G} [IsHaarMeasure ν] [SFinite ν] [ν.IsInvInvariant] [ν.IsMulRightInvariant]
    (hν : IsAddHaarMeasure (ν.map F.e.exp.symm))

include b FR zero hν

theorem kclose (j : κ) :
    RayPower F.e (fun g p => size p ((tr.R.second (A.m j)).field g)) (F.i (v none)) (z.c/2) :=
  drift_bound F.H v b hν (tr.R.second (A.m j)).continuous tr.R.P none
    (by linarith [z.cost] : 0 < z.c) (by change z.c < 2; linarith [z.short])
    (second_one _ _) (fun _ hr => A.old_second F v tr b _ hr)
    (A.second_defect F v tr b FR zero z (A.marked j))
    (A.second_high F v tr b FR zero z hν j) (A.little F v tr _)

end Plan

end QINilpotent.PaperI.Traces
