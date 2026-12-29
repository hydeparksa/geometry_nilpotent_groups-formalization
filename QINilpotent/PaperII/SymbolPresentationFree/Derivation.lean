module

public import QINilpotent.PaperII.SymbolPresentationFree.Lift
public import QINilpotent.PaperII.SymbolPresentationFree.Grading

/-! Extending a horizontal endomorphism as a grading-preserving derivation by using the tangent Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open scoped TensorProduct

variable {E Y W : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {j k n q : ℕ}

section
variable (L : Type*) [LieRing L] [LieAlgebra ℂ L]

noncomputable def tangent : ProductLaw (L × L) where
  op := LinearMap.mk₂ ℂ
    (fun u v => (⁅u.1,v.1⁆,⁅u.2,v.1⁆ + ⁅u.1,v.2⁆))
    (by intros; simp only [Prod.fst_add,Prod.snd_add,add_lie,Prod.mk_add_mk]; congr 1;abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_lie,Prod.smul_mk,smul_add])
    (by intros; simp only [Prod.fst_add,Prod.snd_add,lie_add,Prod.mk_add_mk];congr 1;abel)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,lie_smul,Prod.smul_mk,smul_add])
  self u := by
    refine Prod.ext (lie_self _) ?_
    change ⁅u.2,u.1⁆ + ⁅u.1,u.2⁆ = 0
    rw [← lie_skew u.1 u.2,add_neg_cancel]
  jacobi u v w := by
    refine Prod.ext (leibniz_lie _ _ _) ?_
    change ⁅u.2,⁅v.1,w.1⁆⁆ + ⁅u.1,⁅v.2,w.1⁆+⁅v.1,w.2⁆⁆ =
      (⁅⁅u.2,v.1⁆ + ⁅u.1,v.2⁆,w.1⁆ + ⁅⁅u.1,v.1⁆,w.2⁆) +
      (⁅v.2,⁅u.1,w.1⁆⁆ + ⁅v.1,⁅u.2,w.1⁆ + ⁅u.1,w.2⁆⁆)
    rw [lie_add,lie_add,add_lie,leibniz_lie u.2,leibniz_lie u.1 v.2,leibniz_lie u.1 v.1]
    abel

end

noncomputable def tangentLift (A : End ℂ E) : Free E →ₗ[ℂ] Free E × Free E :=
  (tangent _).extend ((generator E).prod ((generator E).comp A))

noncomputable def derivation (A : End ℂ E) : End ℂ (Free E) :=
  (LinearMap.snd _ _ _).comp (tangentLift A)

theorem derivation_gen (A : End ℂ E) (x : E) :
    derivation A (generator E x) = generator E (A x) := by
  rw [derivation,LinearMap.comp_apply,tangentLift,ProductLaw.extend_gen]
  rfl

theorem tangent_fst (A : End ℂ E) (x) : (tangentLift A x).1 = x := by
  induction x using free_induction with
  | gen v => rw [tangentLift,ProductLaw.extend_gen];rfl
  | zero => rw [map_zero];rfl
  | add v w p q => rw [map_add,Prod.fst_add,p,q]
  | mul t v p => rw [map_smul,Prod.smul_fst,p]
  | bracket v w p q =>
    unfold tangentLift at *
    rw [ProductLaw.extend_lie]
    exact congrArg₂ (fun x y : Free E => ⁅x,y⁆) p q

theorem derivation_lie (A : End ℂ E) (x y) :
    derivation A ⁅x,y⁆ = ⁅derivation A x,y⁆ + ⁅x,derivation A y⁆ := by
  have t := tangent_fst A x
  have s := tangent_fst A y
  unfold derivation tangentLift at *
  rw [LinearMap.comp_apply,ProductLaw.extend_lie]
  exact congrArg₂ (fun (u v : Free E) => ⁅derivation A x,v⁆ + ⁅u,derivation A y⁆) t s

theorem derivation_preserves (A : End ℂ E) {x : Free E} (v : x ∈ part E n) :
    derivation A x ∈ part E n := by
  induction v using Submodule.span_induction with
  | mem x m =>
    change Monomial E n x at m
    induction m with
    | single u => rw [derivation_gen];exact part_one _
    | bracket p q a b =>
      rw [derivation_lie]
      exact Submodule.add_mem _ (part_bracket a q.mem) (part_bracket p.mem b)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ p q => rw [map_add];exact Submodule.add_mem _ p q
  | smul _ _ _ p => rw [map_smul];exact Submodule.smul_mem _ _ p

end SymbolComplex.Presentation

end QINilpotent.PaperII
