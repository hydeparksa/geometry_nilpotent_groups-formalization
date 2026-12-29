module

public import QINilpotent.PaperI.TransportInner.Improve

/-! All measurements modulo the common kernel are linear combinations of rows read by a second mark. Letting that mark vary gives power infimum at most two thirds. -/
@[expose] public section
namespace QINilpotent.PaperI.Transport
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Detection Scaling Measure Geometry
open Estimates Transfer Areas Powers Traces

variable {U : Type*} [AddCommGroup U] [Module ℝ U] {T : Triple U ℝ}
variable {G L Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {N : Submodule ℝ L} {m : L →ₗ[ℝ] U} {f : Dual ℝ U → G → Hilbert μ}
    {c k : ℕ} {C : CentralFiltration e c}
    {D J K : Subgroup G} {s b t : ℝ} {d : U} {Y : L} {l : Dual ℝ U}

open Loops
variable (h : InnerLists C S N m T f k) (reg : e.matches J (region N m T))
    (cost : RadicalCosts T J (rowSize f) s b)
variable [IsProbabilityMeasure μ] [FiniteDimensional ℝ U]
    (red : Reduced T) (hd : Definite T d) (hy : Y ∈ N) (my : m Y = d)
    (len : ∀ l, Length J (rowSize f l))
variable (full : e.matches D N)
    (hs : 0 ≤ s) (hs' : s < 1/3) (ps : prices T J (rowSize f) s)
    (ht : 0 ≤ t) (ht' : t < 1/2) (pt : prices T D (rowSize f) t)
    (onto : ∀ x, ∃ X ∈ N, m X = x)

theorem common_obstruction (T : Triple U ℝ) :
    T.common.dualAnnihilator ≤ obstruction T ⊤ ⊤ := by
  intro l hl
  apply obstruction_mem.mpr
  intro x hx
  apply (Submodule.mem_dualAnnihilator _).mp hl
  exact T.mem_common.mpr fun y z => hx y Submodule.mem_top z Submodule.mem_top

namespace InnerLists
include h reg red len full hs hs' ps ht ht' pt onto

theorem marked (x y : U) (hb : 2/3 < b) :
    PowerOn J (rowSize f ((T.T x).flip y)) b := by
  obtain ⟨Y,hy,rfl⟩ := onto y
  refine (len _).intrinsic (C := C) reg (by linarith) fun Z hz => ?_
  let X := fun j : Bool => cond j Z Y
  have hx : ∀ j, X j ∈ N := by rintro (_|_); exact hy; exact hz.1
  let W := h.model Bool
  obtain ⟨sys⟩ := h.provide X hx
  have list := weighted_letters W.substitution (basis Bool) (Loops.travel (2/3))
    (by rintro (_|_) <;> norm_num [Loops.travel])
  apply (h.power X true _ b).mp
  exact measured_power W.H (basis Bool) sys list (h.raw_rows X hx)
    (fun l hl => (h.power X true l s).mpr ((ps l hl).ray reg hz hs))
    (fun l hl => (h.power X false l t).mpr ((pt l hl).ray full hy ht))
    red hz.2 hs' ht' x hb

theorem common (row : RowSize J (rowSize f)) (hb : 2/3 < b) :
    ModPower J (rowSize f) T.common b := by
  intro l hl
  refine row.span (by linarith) ?_ (common_obstruction T hl)
  rintro _ ⟨x,_,y,_,rfl⟩
  exact h.marked reg red len full hs hs' ps ht ht' pt onto x y hb

end InnerLists

end QINilpotent.PaperI.Transport
