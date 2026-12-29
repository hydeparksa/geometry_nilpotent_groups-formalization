module

public import QINilpotent.PaperI.TraceTime.List

/-! The second estimates transport in the same way as the first. At a derived letter the strict form of the kappa bound is convenient. -/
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

namespace Source
variable (E : Source e S f) {B : Submodule ℝ U} {X Y : Submodule ℝ (Dual ℝ U)}
    {r t s : ℝ} {l : Dual ℝ U} {Z : L}

variable {V κ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype κ]
    (F : Geometry.Free.Model V E.n) (v : Basis κ ℝ V) (x : κ → L)
variable (tr : E.Run F v x) {σ : DyadicLaw F.G} {a : κ → ℝ}
    (b : Letters σ F.e (fun j => F.i (v j)) a)


omit [Fintype κ] in
theorem run_second (j : κ) (y : U) :
    RayPower F.e (fun z p => size p ((tr.R.second y).field z)) (F.i (v j)) t ↔
      RayPower e (E.k y) (x j) t := by
  simp_rw [tr.secondary]
  exact power_on_letter E.C F v x E.bound (w := E.k y) j

omit [Fintype κ] in
theorem run_kappa {j : κ} (hj : x j ∈ derived e E.N) (hr : E.time (x j) < r)
    (i : ι) (d : ℝ) (hd : 1 - (f.w i:ℝ)/2 + r/2 < d) :
    RayPower F.e (fun z p => size p ((tr.R.second (f.e i)).field z)) (F.i (v j)) d :=
  (E.run_second F v x tr j _).mpr (E.inflated hj hr i _ hd)

omit [Fintype κ] in
theorem run_kappa_uniform {j : κ} (hj : x j ∈ derived e E.N) (hr : 3/2 + E.time (x j) < r)
    (i : ι) :
    RayPower F.e (fun z p => size p ((tr.R.second (f.e i)).field z)) (F.i (v j)) (r/2) := by
  obtain ⟨w,hw,hw'⟩ := exists_between (show E.time (x j) < r - 3/2 by linarith)
  refine E.run_kappa F v x tr hj hw i _ ?_
  have hi := (Kappa.bounds f i).1
  unfold Kappa.half at hi
  linarith

end Source

end QINilpotent.PaperI.Traces
