module

public import QINilpotent.PaperI.ThresholdFlag.Step

/-! Prepending one central direction to a finite flag on its fixed subspace. -/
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
namespace Step
variable {M : Space S} {x : E}

structure Fragment (e : ExpChart G L) {S : Action G E} (M : Space S) (n : ℕ) where
  X : Fin n → L
  B : Fin n → Space S
  sub : ∀ i, (B i).W ≤ M.W
  central : ∀ i, Central e S (B i) (X i)
  free : ∀ i x, x ∈ (B i).W → Fixed e S (X i) x → x = 0
  orth : ∀ i j, i ≠ j → (B i).W ≤ (B j).Wᗮ
  natural : ∀ R : Space S, Set.MapsTo R.P M.W M.W → ∀ i, Set.MapsTo R.P (B i).W (B i).W
  cover : ∀ x, ∑ i, (B i).P x = M.P x - (Space.fixed S ⊤).P x

def Finishes (e : ExpChart G L) {S : Action G E} (M : Space S) :=
  ∃ n : ℕ, Nonempty (Fragment e M n)

theorem stop (e : ExpChart G L) (S : Action G E) : Finishes e (Space.fixed S ⊤) := by
  refine ⟨0,⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun _ => ?_⟩⟩⟩
  simp

theorem prepend (h : Central e S M Y) (tail : Finishes e (nextSpace h)) : Finishes e M := by
  obtain ⟨n,⟨T⟩⟩ := tail
  refine ⟨n+1,⟨⟨Fin.cons Y T.X,Fin.cons (piece h) T.B,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact piece_sub h
    | succ i => exact (T.sub i).trans (sub h)
  · intro i
    cases i using Fin.cases with
    | zero => exact fun g t x hx => h _ _ _ (piece_sub h hx)
    | succ i => exact T.central i
  · intro i
    cases i using Fin.cases with
    | zero => exact piece_free h
    | succ i => exact T.free i
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact fun h => (h rfl).elim
      | succ j => exact fun _ => (piece_orth h).trans (Submodule.orthogonal_le (T.sub j))
    | succ i =>
      cases j using Fin.cases with
      | zero => exact fun _ => (T.sub i).trans (flip (piece_orth h))
      | succ j => exact fun ne => T.orth i j (fun he => ne (congrArg Fin.succ he))
  · intro R hr i
    have stable : Set.MapsTo R.P (nextSpace h).W (nextSpace h).W := by
      intro x hx
      exact ⟨hr hx.1,fun t => by rw [← R.comm,hx.2 t]⟩
    cases i using Fin.cases with
    | zero =>
      intro x hx
      have hm : x ∈ (piece h).W := hx
      refine ⟨hr hm.1,(Submodule.mem_orthogonal _ _).mpr ?_⟩
      intro y hy
      rw [← R.symm]
      exact (Submodule.mem_orthogonal _ _).mp hm.2 _ (stable hy)
    | succ i => exact T.natural R stable i
  intro x
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,T.cover,piece_proj]
  abel

theorem complete {e : ExpChart G L} (tail : Finishes e (Space.whole S)) :
    ∃ n : ℕ, Nonempty (Flag e S (Fin n)) := by
  obtain ⟨n,⟨T⟩⟩ := tail
  refine ⟨n,⟨⟨T.X,T.B,T.central,T.free,T.orth,fun x => ?_⟩⟩⟩
  rw [T.cover,(Space.whole S).eq (show x ∈ (Space.whole S).W from Submodule.mem_top)]

end Step

end Threshold

end QINilpotent.PaperI
