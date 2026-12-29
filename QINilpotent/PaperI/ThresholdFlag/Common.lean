module

public import QINilpotent.PaperI.ThresholdFlag.Admissible

/-! The angular projections form a common sequence in the sense used for stable markings. -/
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
variable {ι : Type*} [Fintype ι]
open Frequency

namespace Flag
variable (F : Flag e S ι)

theorem below (j : ℕ) (i : ι) : (F.band hS j i).piece.W ≤ (F.cuts hS j).W := by
  intro x hx
  have he := (F.cuts hS j).mem x
  rwa [F.single hS j i ((F.band hS j i).sub hx),(F.band hS j i).piece.eq hx] at he

theorem free_cut (j : ℕ) : (F.cuts hS j).W ≤ (Space.fixed S ⊤).Wᗮ := by
  intro x hx
  rw [← (F.cuts hS j).eq hx,F.proj]
  exact Submodule.sum_mem _ (fun i _ =>
    F.no_constant i ((F.band hS j i).sub ((F.band hS j i).piece.mem x)))

omit [CompleteSpace E] [Fintype ι] in
theorem derivative_sum {p q : ι → E} (s : Finset ι) (d : ∀ i, S.HasD e Y (p i) (q i)) :
    S.HasD e Y (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Action.HasD.zero (e := e) (S := S) Y)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (d i).add ih

variable [IsTopologicalGroup G]

theorem admissible {P : ℕ → Space S} (common : Common e P) (j : ℕ) :
    Admissible e (F.cuts hS j) := by
  refine ⟨F.free_cut hS j,fun α hα => ?_⟩
  have ha (i : ι) := ((F.band hS j i).admissible (radius_pos j) (F.no_constant i) common).solve α hα
  choose p hp d using ha
  refine ⟨∑ i, p i,Submodule.sum_mem _ (fun i _ => F.below hS j i (hp i)),fun a => ?_⟩
  rw [F.proj]
  exact derivative_sum _ (fun i => d i a)

theorem common [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c) :
    Common e (F.cuts hS) := by
  obtain ⟨P,hP⟩ := exists_common C hS
  exact ⟨F.admissible hS hP,F.strong hS⟩

end Flag

end Threshold

end QINilpotent.PaperI
