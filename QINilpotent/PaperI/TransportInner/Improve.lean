module

public import QINilpotent.PaperI.TransportInner.Costs

/-! Compare a positive-letter ray with any radical ray. The comparison can be made on a two-letter list. -/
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

namespace InnerLists
include h reg cost red hd hy my len

theorem improve (hl : l ∈ (radical T).dualAnnihilator)
    {r a : ℝ} (lt : s+b < 1+r) (hr : 0 < r) (hr' : r < 1)
    (ha : a < r) (fresh : RayPower e (rowSize f l) Y a) :
    PowerOn J (rowSize f l) r := by
  refine (len l).intrinsic (C := C) reg hr.le fun Z hz => ?_
  let X := fun j : Bool => cond j Y Z
  have hx : ∀ j, X j ∈ region N m T := by
    rintro (_|_)
    · exact hz
    exact ⟨hy,show m Y ∈ radical T from my.symm ▸ first_le_radical T hd.1⟩
  let W := h.model Bool
  obtain ⟨sys⟩ := h.provide X (fun j => (hx j).1)
  apply (h.power X false l r).mp
  exact free_improve W.H (basis Bool) sys W.substitution (h.bounds reg cost X hx)
    red cost.le hd (fun j => (hx j).2) (Y := true) my hl lt hr hr' ha
    ((h.power X true l a).mpr fresh) false

theorem restricted {r a : ℝ} (lt : s+b < 1+r) (hr : 0 < r) (hr' : r < 1)
    (ha : 0 ≤ a) (ha' : a < r) (p : e.matches K (passiveRegion N m T))
    (base : prices T K (rowSize f) a) : prices T J (rowSize f) r := by
  have mem : Y ∈ passiveRegion N m T :=
    ⟨hy,show m Y ∈ T.first from my.symm ▸ hd.1⟩
  exact fun l hl => h.improve reg cost red hd hy my len hl lt hr hr' ha'
    ((base l hl).ray p mem ha)

end InnerLists

end QINilpotent.PaperI.Transport
