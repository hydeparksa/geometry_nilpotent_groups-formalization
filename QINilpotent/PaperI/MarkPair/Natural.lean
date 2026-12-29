module

public import QINilpotent.PaperI.MarkPair.Pair

/-! Naturality, antisymmetry and equivariance for brackets of fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology
open scoped RealInnerProductSpace

variable {E U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)

theorem natural [FiniteDimensional ℝ V] (γ : V →ₗ[ℝ] V →ₗ[ℝ] Z)
    (k : U →ₗ[ℝ] V) (m : W →ₗ[ℝ] Z)
    (h : ∀ v w, m (β v w) = γ (k v) (k w)) (p q : Values U E) :
    m (pair β p q) = pair γ (push k p) (push k q) := by
  induction p using Mark.induction with
  | zero => simp
  | add p p' hp hp' => simp only [map_add,LinearMap.add_apply,hp,hp']
  | pure v x =>
    induction q using Mark.induction with
    | zero => simp
    | add q q' hq hq' => simp only [map_add,hq,hq']
    | pure w y => rw [push_simple,push_simple,on_simple,on_simple,map_smul,h]

theorem skew (h : ∀ v w, β v w = -β w v) (p q : Values U E) :
    pair β p q = -pair β q p := by
  induction p using Mark.induction with
  | zero => simp
  | add p p' hp hp' => simp only [map_add,LinearMap.add_apply,hp,hp',neg_add]
  | pure v x =>
    induction q using Mark.induction with
    | zero => simp
    | add q q' hq hq' => simp only [map_add,LinearMap.add_apply,hq,hq',neg_add]
    | pure w y => rw [on_simple,on_simple,h v w,smul_neg,real_inner_comm]

theorem equivariant (r : Module.End ℝ U) (t : Module.End ℝ W)
    (h : ∀ v w, t (β v w) = β (r v) w + β v (r w)) (p q : Values U E) :
    t (pair β p q) = pair β (push r p) q + pair β p (push r q) := by
  induction p using Mark.induction with
  | zero => simp
  | add p p' hp hp' =>
    simp only [map_add,LinearMap.add_apply,hp,hp']
    abel
  | pure v x =>
    induction q using Mark.induction with
    | zero => simp
    | add q q' hq hq' =>
      simp only [map_add,hq,hq']
      abel
    | pure w y => rw [push_simple,push_simple,on_simple,on_simple,on_simple,map_smul,h,smul_add]

end QINilpotent.PaperI.Mark
