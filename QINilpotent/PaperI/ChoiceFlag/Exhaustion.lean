module

public import QINilpotent.PaperI.ChoiceFlag.Flag

/-! An exhaustion starts at zero and commutes with every admissible cut. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]

def empty (S : Action G E) : Space S where
  W := ⊥
  closed := by simpa only [Submodule.bot_coe] using (isClosed_singleton (X := E) (x := 0))
  stable := fun _ _ h => by rw [Submodule.mem_bot] at h ⊢; rw [h,map_zero]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem empty_proj (x : E) : (empty S).P x = 0 :=
  (Submodule.mem_bot ℝ).mp ((empty S).mem x)

theorem empty_admissible : Admissible e (empty S) := by
  refine ⟨bot_le,fun _ _ => ⟨0,Submodule.zero_mem _,fun a => ?_⟩⟩
  rw [empty_proj]
  exact Action.HasD.zero a

structure Exhaustion (e : ExpChart G L) (S : Action G E) where
  Q : ℕ → Space S
  start : Q 0 = empty S
  mono : Monotone (fun j => (Q j).W)
  common : Common e Q
  universal : ∀ j, Universal (Q j)

theorem exhaustion [FiniteDimensional ℝ L] {c : ℕ} (C : CentralFiltration e c)
    (strong : S.Strong) : Nonempty (Exhaustion e S) := by
  obtain ⟨n,F,natural⟩ := natural_flag C S
  obtain ⟨φ,hφ,mono⟩ := increasing F natural strong
  let Q : ℕ → Space S := fun n => Nat.casesOn n (empty S) (fun j => F.cuts strong (φ j))
  have h := F.common strong C
  refine ⟨Q,rfl,monotone_nat_of_le_succ ?_,⟨?_,?_⟩,?_⟩
  · rintro (_|j)
    · exact bot_le
    exact mono (Nat.le_succ j)
  · rintro (_|j)
    · exact empty_admissible
    exact h.cut _
  · intro x
    exact (tendsto_add_atTop_iff_nat 1).mp ((h.strong x).comp hφ.tendsto_atTop)
  · rintro (_|j)
    · intro R x hx
      change x ∈ (⊥ : Submodule ℝ E) at hx
      rw [Submodule.mem_bot] at hx
      rw [hx,map_zero]
      exact Submodule.zero_mem _
    exact universal_cut F natural strong _

end QINilpotent.PaperI.Choices
