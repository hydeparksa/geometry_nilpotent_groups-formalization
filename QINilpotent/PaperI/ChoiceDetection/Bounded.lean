module

public import QINilpotent.PaperI.ChoiceDetection.Interleave

/-! A single common sequence characterises all bounded scalar combinations of a tuple. -/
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

def Readable (e : ExpChart G L) (F : Space S → W) : Prop :=
  ∀ l : Dual ℝ W, (fun M => l (F M)) ∈ observations e S

def pull {ι : Type*} (F : ι → W) : Dual ℝ W →ₗ[ℝ] (ι → ℝ) where
  toFun l m := l (F m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Exhaustion

variable (A : Exhaustion e S) {F : Space S → W} (hF : Readable e F)

noncomputable def tests (F : Space S → W) : Submodule ℝ (Dual ℝ W) :=
  A.finite.comap (pull F)

include hF in
theorem tests_iff (l : Dual ℝ W) :
    l ∈ A.tests F ↔ Summable (A.variation (fun M => l (F M))) :=
  ⟨fun h => h.2,fun h => ⟨hF l,h⟩⟩

include hF in
theorem detects [FiniteDimensional ℝ W] :
    ∃ P : ℕ → Space S, Common e P ∧ Monotone (fun j => (P j).W) ∧
      ∀ l : Dual ℝ W, (∃ K, ∀ n, |l (F (P n))| ≤ K) → l ∈ A.tests F := by
  obtain ⟨r,t,d⟩ := schedule A.After (fun M => Dual.eval ℝ W (F M)) (A.tests F)
    (fun _ _ _ a b => b.mono a) (fun l h n => A.unbounded (hF l) h n n)
    ⟨empty S,A.after_empty⟩
  obtain ⟨s,P,hs,hP,mono,eq⟩ := A.interleave r t
  refine ⟨P,hP,mono,fun l h => d s hs l ?_⟩
  obtain ⟨K,b⟩ := h
  refine ⟨K+K,fun i => ?_⟩
  change |l (F (r i (s i)))| ≤ K+K
  rw [eq _ (hF l)]
  exact (abs_sub _ _).trans (add_le_add (b _) (b _))

end Exhaustion

end QINilpotent.PaperI.Choices
