module

public import QINilpotent.PaperI.ChoiceLimit.Affine

/-! Paper I, the affine description, one sequence for all target values, and the prescribed ordinary slice. -/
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
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {F : Space S → W} {P : ℕ → Space S} {c y : W}
variable [FiniteDimensional ℝ W]
namespace Exhaustion
variable (A : Exhaustion e S) (hF : Readable e F)

theorem necessary (h : Attainable e F c y) : y ∈ A.values F c := by
  obtain ⟨R,hR,d⟩ := h
  obtain ⟨Λ,correct,b⟩ := From.iff_eval.mp d
  intro l hl
  have t := A.common_limit (f := pull F l) hl hR
  exact (b l).trans (congrArg (l c + ·) (correct _ _ t))

theorem values_nonempty (F : Space S → W) (c : W) : (A.values F c : Set W).Nonempty := by
  obtain ⟨Λ,h⟩ := limit_exists
  exact ⟨_,A.necessary ⟨_,A.common,Λ,h,rfl⟩⟩

include hF in
theorem th_allchoices :
    ∃ P : ℕ → Space S, Common e P ∧ Monotone (fun j => (P j).W) ∧
      ∀ c y, (Attainable e F c y ↔ y ∈ A.values F c) ∧
        (y ∈ A.values F c ↔ From P F c y) := by
  obtain ⟨R,hR,mono,test⟩ := A.detects hF
  refine ⟨R,hR,mono,fun c y => ?_⟩
  have realise (hy : y ∈ A.values F c) : From R F c y := by
    have comp (l : Dual ℝ W) (b : ℝ) (t : Tendsto (fun n => l (F (R n))) atTop (𝓝 b)) :
        l (y-c) = b := by
      obtain ⟨K,bk⟩ := t.abs.bddAbove_range
      have hl := test l ⟨K,fun n => bk (Set.mem_range_self n)⟩
      have eq := tendsto_nhds_unique (A.common_limit (f := pull F l) hl hR) t
      rw [map_sub,hy l hl,add_sub_cancel_left]
      exact eq
    obtain ⟨Λ,d,a⟩ := prescribe (F ∘ R) (y-c) comp
    refine From.iff_eval.mpr ⟨Λ,d,fun l => ?_⟩
    change l y = l c + Λ (fun n => l ((F ∘ R) n))
    rw [a l,map_sub,add_sub_cancel]
  exact ⟨⟨A.necessary,fun h => ⟨R,hR,realise h⟩⟩,realise,fun h => A.necessary ⟨R,hR,h⟩⟩

include hF in
theorem prescribe_ordinary {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p : W →ₗ[ℝ] V) :
    ∃ P : ℕ → Space S, Common e P ∧ Monotone (fun j => (P j).W) ∧
      ∀ c y x, y ∈ slice (A.values F c) p x ↔
      ∃ Λ : Dual ℝ (ℕ → ℝ), Extends Λ ∧ c + vectorLimit Λ (F ∘ P) = y ∧
        p c + vectorLimit Λ (fun j => p (F (P j))) = x := by
  obtain ⟨R,hR,mono,h⟩ := A.th_allchoices hF
  refine ⟨R,hR,mono,fun c y x => ⟨?_,?_⟩⟩
  · rintro ⟨a,b⟩
    obtain ⟨Λ,d,rfl⟩ := (h c y).2.mp a
    rw [map_add,limit_map] at b
    exact ⟨Λ,d,rfl,b⟩
  rintro ⟨Λ,d,rfl,b⟩
  exact ⟨(h c _).2.mpr ⟨Λ,d,rfl⟩,by rw [map_add,limit_map]; exact b⟩

end Exhaustion

end QINilpotent.PaperI.Choices
