module

public import QINilpotent.PaperI.TransportInner.Rates

/-! For each regular row the power infima on the positive flow, the passive subgroup and the radical subgroup coincide. -/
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
variable (pass : e.matches K (passiveRegion N m T)) (rates : Ordered.Rates T D J (rowSize f))

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [FiniteDimensional ℝ U] in
theorem passive_le (p : e.matches K (passiveRegion N m T))
    (r : e.matches J (region N m T)) : K ≤ J :=
  subgroup_mono p r fun _ hx => ⟨hx.1,first_le_radical T hx.2⟩

namespace InnerLists
include h reg red hd hy my len rates

theorem compare (hl : l ∈ (radical T).dualAnnihilator) :
    threshold (PowerOn J (rowSize f l)) ≤ threshold (RayPower e (rowSize f l) Y) := by
  obtain ⟨s,b,cost,lt⟩ := radical_costs rates
  have hh := ray_height zero_le_one (h.raw l Y hy)
  refine Height.bound hh.nonneg fun a ha => ?_
  by_cases small : a < 1
  · obtain ⟨r,hr,hr'⟩ := exists_between ha
    exact h.improve reg cost red hd hy my len hl (by linarith [hh.nonneg]) (hh.nonneg.trans_lt ha)
      small hr' (hh.above hr)
  obtain ⟨t,_,ht,price⟩ := rates.passive
  exact (price l hl).raise (by linarith)

include pass

theorem infima (hl : l ∈ (radical T).dualAnnihilator) :
    threshold (RayPower e (rowSize f l) Y) = threshold (PowerOn K (rowSize f l)) ∧
    threshold (PowerOn K (rowSize f l)) = threshold (PowerOn J (rowSize f l)) := by
  obtain ⟨s,hs,_,pt⟩ := rates.passive
  have sub := passive_le pass reg
  have hm := group_height hs (pt l hl)
  have hk := group_height hs ((pt l hl).restrict sub)
  have hy' : Y ∈ passiveRegion N m T := ⟨hy,show m Y ∈ T.first from my.symm ▸ hd.1⟩
  have p := h.compare reg red hd hy my len rates hl
  have q : threshold (RayPower e (rowSize f l) Y) ≤ threshold (PowerOn K (rowSize f l)) :=
    hk.entails fun _ ha hp => hp.ray pass hy' ha
  have r : threshold (PowerOn K (rowSize f l)) ≤ threshold (PowerOn J (rowSize f l)) :=
    hm.entails fun _ _ hp => hp.restrict sub
  exact ⟨q.antisymm (r.trans p),r.antisymm (p.trans q)⟩

theorem regular_infimum :
    regularCost T K (rowSize f) = regularCost T J (rowSize f) := by
  obtain ⟨s,hs,_,pt⟩ := rates.passive
  have sub := passive_le pass reg
  have hm := prices_height T J (rowSize f) hs pt
  have hk := prices_height T K (rowSize f) hs (show prices T K (rowSize f) s from
    fun l hl => (pt l hl).restrict sub)
  apply le_antisymm
  · exact hm.entails fun _ _ hp l hl => (hp l hl).restrict sub
  refine regular_le _ _ _ hk.nonneg (fun l hl => group_height hs (pt l hl)) ?_
  intro l hl
  rw [← (h.infima reg red hd hy my len pass rates hl).2]
  exact row_le_regular T K _ hk hl

end InnerLists

end QINilpotent.PaperI.Transport
