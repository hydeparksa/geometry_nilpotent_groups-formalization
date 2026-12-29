module

public import QINilpotent.PaperI.Compatible.Ordinary

/-! The twisted primitive changes by the cut of the first logarithm of the relative gauge. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {S : Action G E}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {M : Space S} {A B : Coeff e U} {p q u : Values U E}
    {x y : L →ₗ[ℝ] Values U E}
    (hp : ∀ f, A.rows.Solves M x p f) (hq : ∀ f, B.rows.Solves M y q f)
    (act : ∀ a, A.r a = B.r a)
    (hu : ∀ a f, S.HasD e a (u f) ((y a - x a - push (A.r a) u) f))

namespace Relative

include hp in
theorem derivative (a : L) (f : Dual ℝ U) :
    S.HasD e a (p f) ((cut M (x a) - push (A.r a) p) f) := by
  have he := (hp f).2 a
  rw [Rows.target_apply,Coeff.on_row,← sub_eq_add_neg] at he
  exact he

include hp hq act hu in
theorem shift [FiniteDimensional ℝ L] (law : smoothLaw e) (hM : Admissible e M) :
    q = p + cut M u := by
  refine Rows.unique law hM hq fun f => ⟨M.W.add_mem (hp _).1 (M.mem _),fun a => ?_⟩
  have d := (derivative hp a f).add ((hu a f).proj M)
  rw [Rows.target_apply,Coeff.on_row,← act a]
  simp only [LinearMap.sub_apply,cut_apply,map_sub] at d
  simp only [map_add,LinearMap.add_apply,← cut_push,cut_apply]
  convert d using 1
  abel

end Relative

end QINilpotent.PaperI.Mark
