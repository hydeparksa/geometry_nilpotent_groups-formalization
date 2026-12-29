module

public import QINilpotent.PaperI.ExampleStrips.Slope

/-! There is exactly one active summand in the velocity at each sample. This gives both pointwise convergence and a uniform bound. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def w (k : ℕ) := Waves.strip.move (P.t k)

theorem regular (k : ℕ) : Strip (P.w k) :=
  Waves.strip.moved (P.valid k)

noncomputable def dv (k : ℕ) (v : V) := P.read k (fun p => fderiv ℝ (P.w k) p v.1)

theorem partial_sum (n : ℕ) (ω : P.L.Ω) (v : V) :
    (∑ i ∈ Finset.range n, P.dv i v ω) =
      if P.L.k ω < n then (P.family.B ω 1 v).1-v.1 else 0 := by
  simp only [dv,read,Finset.sum_ite_eq,Finset.mem_range,P.jet,w]

theorem finite_bound (v : V) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ ω, ‖∑ i ∈ Finset.range n, P.dv i v ω‖ ≤ C := by
  obtain ⟨C,h⟩ := P.family.jet_bound v
  refine ⟨max C 0 + ‖v.1‖,fun n ω => ?_⟩
  rw [P.partial_sum]
  split
  · exact (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans
      ((h ω).trans (le_max_left _ _))) le_rfl)
  rw [norm_zero]
  exact add_nonneg (le_max_right _ _) (norm_nonneg _)

noncomputable def profile : Profile P.family where
  d k ω := R k • P.read k (P.w k) ω
  p := P.dv
  value k := P.cost _ (P.regular _)
  slope k v := P.rate k (P.regular _) v
  diff k v ω := P.derivative k (P.regular _) ω v
  limit v ω := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (P.L.k ω)] with n hn
    rw [P.partial_sum,ite_eq_left hn]
  bound := P.finite_bound

theorem identity : P.family.Identity := P.profile.expansion.identity

theorem marked : P.family.F.Marked e P.T.S P.family.θ :=
  P.profile.expansion.marked

end Pattern

end QINilpotent.PaperI.Examples.Strips
