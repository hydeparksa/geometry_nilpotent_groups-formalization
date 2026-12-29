module

public import QINilpotent.PaperI.ThresholdPair.Finite

/-! The invariant-space differences of a central flag. The index set can include zero summands. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Cuts Mark
open scoped RealInnerProductSpace
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {Y : L} {v u : E} (hS : S.Strong)

structure Flag (e : ExpChart G L) (S : Action G E) (ι : Type*) [Fintype ι] where
  X : ι → L
  M : ι → Space S
  central : ∀ i g (t : ℝ) x, x ∈ (M i).W →
    S.T g (S.T (e.exp (t • X i)) x) = S.T (e.exp (t • X i)) (S.T g x)
  free : ∀ i x, x ∈ (M i).W → (∀ t : ℝ, S.T (e.exp (t • X i)) x = x) → x = 0
  orth : ∀ i j, i ≠ j → (M i).W ≤ (M j).Wᗮ
  cover : ∀ x, ∑ i, (M i).P x = x - (Space.fixed S ⊤).P x

namespace Flag
variable {ι : Type*} [Fintype ι] (F : Flag e S ι)

theorem no_constant (i : ι) : (F.M i).W ≤ (Space.fixed S ⊤).Wᗮ := by
  intro x hx
  have h : (Space.fixed S ⊤).P x = 0 := by
    have e := F.cover x
    rw [Finset.sum_eq_single i,(F.M i).eq hx] at e
    · exact sub_eq_self.mp e.symm
    · exact fun j _ ne => (F.M j).kill (F.orth i j (Ne.symm ne) hx)
    simp
  exact (Space.fixed S ⊤).W.starProjection_apply_eq_zero_iff.mp h

end Flag

end Threshold

end QINilpotent.PaperI
