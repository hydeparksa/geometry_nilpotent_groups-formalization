module

public import QINilpotent.PaperII.Euler.Integral

/-! Equivariant differentials on the exterior algebra.
The boundary of every one-chain is zero for Lie algebra homology. -/
@[expose] public section
namespace QINilpotent.PaperII.Euler
open Module Filter Topology Set Metric Forms Homology MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] {n : ℕ}
    {C : Type*} [Group C] [TopologicalSpace C]

structure Differential (A : LinearAction C L) where
  d : ∀ n : ℕ, Chain L (n+1) →ₗ[ℝ] Chain L n
  first : d 0 = 0
  square : ∀ n, LinearMap.range (d (n+1)) ≤ LinearMap.ker (d n)
  natural : ∀ n, (A.chains (n+1)).respects (A.chains n) (d n)

namespace Differential

variable {A : LinearAction C L} (δ : Differential A)

/-- Dimension of the fixed part of homology in degree n+1. -/
noncomputable def betti (n : ℕ) :=
  (A.chains (n+1)).fixedDimension (δ.d n) (LinearMap.range (δ.d (n+1)))

noncomputable def boundariesRank (n : ℕ) :=
  finrank ℝ (LinearMap.range (δ.d n) ⊓ (A.chains n).fixed : Submodule ℝ (Chain L n))

theorem boundaries_zero (h : δ.d n = 0) : δ.boundariesRank n = 0 := by
  unfold boundariesRank
  rw [LinearMap.range_eq_bot.mpr h,bot_inf_eq]
  simp

theorem bottom : δ.boundariesRank 0 = 0 := by
  exact δ.boundaries_zero δ.first

theorem top : δ.boundariesRank (finrank ℝ L) = 0 := by
  let m := finrank ℝ L
  have hs : Subsingleton (Chain L (m+1)) :=
    (Module.finrank_zero_iff (R:=ℝ)).mp (by
      rw [chain_finrank,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)])
  have hz : δ.d m = 0 := LinearMap.ext fun x => by
    rw [Subsingleton.elim x 0,map_zero,LinearMap.zero_apply]
  exact δ.boundaries_zero hz

variable [MeasurableSpace C] [BorelSpace C] [IsTopologicalGroup C] [CompactSpace C]
    (μ : Measure C) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

include μ

theorem dimension (n : ℕ) : finrank ℝ (A.chains (n+1)).fixed =
    δ.betti n + δ.boundariesRank (n+1) + δ.boundariesRank n :=
  CompactAction.dimension μ _ _ _ _ (δ.natural n) (δ.square n)

theorem cycle (hn : δ.betti n ≠ 0) : ∃ x ∈ (A.chains (n+1)).fixed,
    δ.d n x = 0 ∧ x ∉ LinearMap.range (δ.d (n+1)) :=
  CompactAction.exists_cycle μ _ _ _ _ (δ.natural n) hn

end Differential

end QINilpotent.PaperII.Euler
