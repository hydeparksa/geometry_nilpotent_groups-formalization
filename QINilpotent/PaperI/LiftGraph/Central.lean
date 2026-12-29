module

public import QINilpotent.PaperI.LiftGraph.Restricted

/-! The consequences of centrality of the third intrinsic term used in the correction. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Type*} [LieRing H] [LieAlgebra ℝ H] [FiniteDimensional ℝ H]
    {N J : LieIdeal ℝ H} {p q : Values H (Hilbert μ)}
    {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]

def Central (N : LieIdeal ℝ H) := ∀ x : H, ∀ z ∈ third N, ⁅x,z⁆ = 0

variable (hc : Central N)
include hc

omit [FiniteDimensional ℝ H] in
theorem Central.commute {x y : H} (hx : x ∈ second N) (hy : y ∈ second N) : ⁅x,y⁆ = 0 := by
  refine kill_bracket (bracket H x) N N ?_ y hy
  intro a ha b hb
  rw [bracket_apply,leibniz_lie,← lie_skew x a,← lie_skew x b,neg_lie,lie_neg,
    ← lie_skew ⁅a,x⁆ b,hc _ _ (LieSubmodule.lie_mem_lie ha hx),
    hc _ _ (LieSubmodule.lie_mem_lie hb hx)]
  simp

omit [FiniteDimensional ℝ H] in
theorem Central.second_zero : ⁅second N,second N⁆ = ⊥ := by
  refine eq_bot_iff.mpr ((LieSubmodule.lie_le_iff _ _ _).mpr ?_)
  intro x hx y hy
  exact (LieSubmodule.mem_bot _).mpr (hc.commute hx hy)

theorem Central.pair_zero (hp : Within (second N) p) (hq : Within (second N) q) :
    pair (bracket H) p q = 0 := by
  have hh := hp.pair_mem hq
  rwa [hc.second_zero,LieSubmodule.mem_bot] at hh

theorem Central.nested (hp : Within N p) {x : H} (hx : x ∈ second N) :
    pair (bracket H) p (push (bracket H x) p) = 0 := by
  have ht : Within (third N) (push (bracket H x) p) := by
    filter_upwards [hp,rep_push (bracket H x) p] with ω hw he
    rw [he,bracket_apply,← lie_skew]
    exact (third N).neg_mem (LieSubmodule.lie_mem_lie hw hx)
  have he : ⁅N,third N⁆ = ⊥ := by
    apply eq_bot_iff.mpr
    exact (LieSubmodule.lie_le_iff _ _ _).mpr fun a _ z hz =>
      (LieSubmodule.mem_bot _).mpr (hc a z hz)
  have hh := hp.pair_mem ht
  rwa [he,LieSubmodule.mem_bot] at hh

end QINilpotent.PaperI.Mark
