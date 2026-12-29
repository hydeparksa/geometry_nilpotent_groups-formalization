module

public import QINilpotent.PaperI.TwistedSecond.Primitive

/-! The action on the second layer contributes a single coboundary, with no error from projecting the relative gauge. -/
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
variable [FiniteDimensional ℝ U] (γ : U →ₗ[ℝ] U →ₗ[ℝ] W)
    (sk : ∀ a b, γ a b = -γ b a) (t : L → Module.End ℝ W)
    (eqv : ∀ a v w, t a (γ v w) = γ (A.r a v) w + γ v (A.r a w))

include hp hu sk eqv

theorem mixed (a : L) :
    pair γ p (y a) - pair γ p (x a) =
      t a (pair γ p u) + pair γ (cut M u) (x a) := by
  have he := ibp γ (derivative hp a) (hu a)
  rw [map_sub,LinearMap.sub_apply,skew γ sk _ u,cut_transfer,
    map_sub,map_sub] at he
  rw [equivariant γ _ _ (eqv a)]
  convert congrArg (fun z => -z + pair γ p (push (A.r a) u)) he.symm using 1 <;> abel

include hq act in
theorem difference [FiniteDimensional ℝ L] (law : smoothLaw e) (hM : Admissible e M) (a : L) :
    K γ M q y a - K γ M p x a =
      (1/2:ℝ) • (t a (pair γ p u) + pair γ (cut M u) (x a + y a)) := by
  have eq := mixed hp hu γ sk t eqv a
  rw [K_apply,K_apply,cut_remove γ (cut_eq (fun f => (hq f).1)),
    cut_remove γ (cut_eq (fun f => (hp f).1)),shift hp hq act hu law hM,
    map_add (pair γ),LinearMap.add_apply,map_add (pair γ (cut M u)),← smul_sub]
  rw [add_sub_right_comm,eq,add_assoc]

end Relative

end QINilpotent.PaperI.Mark
