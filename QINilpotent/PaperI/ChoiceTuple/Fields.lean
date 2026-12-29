module

public import QINilpotent.PaperI.ChoiceTuple.Linear

/-! Projection compatibility is preserved by linear maps, sums and differences of fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace
open Mark

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {F D : Space S → W}
variable {p q : Space S → Values U E}

theorem Readable.tuple {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] {f : Space S → ∀ i, V i}
    (h : ∀ i, Readable e (fun M => f M i)) : Readable e f := by
  classical
  have b := Readable.sum Finset.univ (A := fun i M => LinearMap.single ℝ V i (f M i))
    (fun i _ => (h i).map _)
  simpa only [LinearMap.single_apply,Finset.univ_sum_single] using b

def Projected (e : ExpChart G L) (p : Space S → Values U E) : Prop :=
  ∀ M, Admissible e M → ∀ N : Space S, N.W ≤ M.W → p N = cut N (p M)

namespace Projected

theorem fixed (e : ExpChart G L) (x : Values U E) :
    Projected (S := S) e (fun M => cut M x) := by
  intro M _ N le
  exact LinearMap.ext (fun _ => (Threshold.nested le _).symm)

theorem sub (hp : Projected e p) (hq : Projected e q) :
    Projected e (fun M => p M - q M) := by
  intro M hm N le
  simp only [hp M hm N le,hq M hm N le,map_sub]

theorem add (hp : Projected e p) (hq : Projected e q) :
    Projected e (fun M => p M + q M) := by
  intro M hm N le
  simp only [hp M hm N le,hq M hm N le,map_add]

theorem push_by (hp : Projected e p) (k : U →ₗ[ℝ] W) :
    Projected e (fun M => push k (p M)) := by
  intro M hm N le
  simp only [hp M hm N le,cut_push]

end Projected

end QINilpotent.PaperI.Choices
