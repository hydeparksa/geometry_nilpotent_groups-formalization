module

public import QINilpotent.PaperI.InnerFixed.Monotone

/-! A fixed field with polynomial moments contributes bounded error on every subgroup. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G] {S : Action G (Hilbert μ)}
    (T : Spatial S) {J : Subgroup G} {x y : G → Hilbert μ} {u : Hilbert μ}

include T in
theorem GainOn.coboundary (hu : PolyMoments μ u)
    (he : ∀ g ∈ J, y g = x g + (S.T g u - u))
    (h : GainOn J (fun g p => size p (x g))) : GainOn J (fun g p => size p (y g)) := by
  have hh : GainOn J (fun _ p => size p u) := GainOn.const hu.allowance
  refine ((hh.add hh).add h).mono ?_
  intro g hg p hp ht
  have hp' : 1 ≤ p := le_trans (by norm_num) hp
  have ha := T.all g (show All u from hu.all)
  rw [he g hg,add_comm]
  apply (size_add (ha.sub hu.all) hp' ht _).trans
  apply add_le_add_left
  simpa only [T.size_eq] using size_sub ha hp' ht u

end QINilpotent.PaperI.Scaling
