module

public import QINilpotent.PaperI.ThresholdFlag.Theorem
public import QINilpotent.PaperI.ThresholdFlag.Common

/-! The invariant spaces from a central flag are preserved by every equivariant orthogonal projection. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}

def Universal (M : Space S) : Prop := ∀ R : Space S, Set.MapsTo R.P M.W M.W

theorem preserved_perp (h : Set.MapsTo N.P M.W M.W) : Set.MapsTo N.P M.Wᗮ M.Wᗮ := by
  intro x hx
  refine (Submodule.mem_orthogonal _ _).mpr ?_
  intro y hy
  rw [← N.symm]
  exact (Submodule.mem_orthogonal _ _).mp hx _ (h hy)

theorem commute (h : Set.MapsTo N.P M.W M.W) (x : E) : M.P (N.P x) = N.P (M.P x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (h (M.mem x))
  rw [← map_sub]
  exact preserved_perp h (M.rest x)

theorem Universal.perp (h : Universal M) : Universal M.perp := fun R => preserved_perp (h R)

theorem Universal.meet (h : Universal M) (k : Universal N) : Universal (M.meet N) :=
  fun R _ hx => ⟨h R hx.1,k R hx.2⟩

variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} [IsTopologicalGroup G] [FiniteDimensional ℝ L] {c : ℕ}
    (C : CentralFiltration e c)
open Threshold

include C in
theorem natural_flag (S : Action G E) :
    ∃ (n : ℕ) (F : Threshold.Flag e S (Fin n)), ∀ i, Universal (F.M i) := by
  have exists_tail : Step.Finishes e (Space.whole S) := by
    refine Step.descend C (k := c) ?_ le_top
    intro a ha x _
    rw [C.stop,Submodule.mem_bot] at ha
    rw [ha,e.zero,S.one]
  obtain ⟨n,⟨T⟩⟩ := exists_tail
  have cover (x : E) : ∑ i, (T.B i).P x = x - (Space.fixed S ⊤).P x := by
    rw [T.cover,(Space.whole S).eq (show x ∈ (Space.whole S).W from Submodule.mem_top)]
  exact ⟨n,⟨T.X,T.B,T.central,T.free,T.orth,cover⟩,fun i R =>
    T.natural R (fun _ _ => Submodule.mem_top) i⟩

end QINilpotent.PaperI.Choices
