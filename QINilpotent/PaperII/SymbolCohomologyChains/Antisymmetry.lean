module

public import QINilpotent.PaperII.SymbolCohomologyChains.Basic

/-! Alternation of insertions and the projection along a complementary line. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Cohom
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k q : ℕ}
    {α : Dual ℂ (Vec L)} {ρ : Dual ℂ (Vec V)} {x y : Vec L} {u : Vec V}
    {B : Vec (Chain L (n+1))} {C : Vec (Chain L (n+2))} {Z : Vec (Chain L n)}

theorem ins_cancel (x y : Vec L) (Z : Vec (Chain L n)) :
    ins (n+1) x (ins n y Z) + ins (n+1) y (ins n x Z) = 0 := by
  induction x using vec_induction with
  | add v w p q =>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm,p,q,zero_add]
  | mul t v p =>
    rw [map_smul,LinearMap.smul_apply,map_smul,LinearMap.smul_apply,map_smul,← smul_add,p,smul_zero]
  | real v =>
    induction y using vec_induction with
    | add z t p q =>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm,p,q,zero_add]
    | mul t z p =>
      rw [map_smul,LinearMap.smul_apply,map_smul,map_smul,LinearMap.smul_apply,← smul_add,p,smul_zero]
    | real w =>
      induction Z using vec_induction with
      | real C =>
        rw [ins_inc,ins_inc,ins_inc,ins_inc,base_inc,base_inc,base_inc,base_inc,← map_add]
        have e : insertAt (n+1) v (insertAt n w C) + insertAt (n+1) w (insertAt n v C) = 0 := by
          rw [insert_swap]
          exact ContinuousLinearMap.ext fun _ => neg_add_cancel _
        rw [e,map_zero]
      | add u z p q =>
        simp only [map_add]
        rw [add_add_add_comm,p,q,zero_add]
      | mul t u p =>
        rw [map_smul,map_smul,map_smul,map_smul,← smul_add,p,smul_zero]

theorem ins_square (x : Vec L) (Z : Vec (Chain L n)) : ins (n+1) x (ins n x Z) = 0 := by
  have t := ins_cancel x x Z
  rw [← two_smul ℂ,smul_eq_zero] at t
  exact t.resolve_left two_ne_zero

noncomputable def remove (α : Dual ℂ (Vec L)) (x : Vec L) (n : ℕ) :
    End ℂ (Vec (Chain L (n+1))) := LinearMap.id - (ins n x).comp (con n α)

theorem remove_apply (α : Dual ℂ (Vec L)) (x : Vec L) (B : Vec (Chain L (n+1))) :
    remove α x n B = B - ins n x (con n α B) := rfl

theorem remove_zero (α : Dual ℂ (Vec L)) (x y : Vec L) (Z : Vec (Chain L 0)) :
    remove α x 0 (ins 0 y Z) = ins 0 (y - α y • x) Z := by
  rw [remove_apply,con_zero,map_smul,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]

theorem remove_succ (α : Dual ℂ (Vec L)) (x y : Vec L) (B : Vec (Chain L (n+1))) :
    remove α x (n+1) (ins (n+1) y B) = ins (n+1) (y - α y • x) (remove α x n B) := by
  rw [remove_apply,remove_apply,eq_sub_of_add_eq (con_ins α y B)]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,ins_square,smul_zero]
  rw [eq_neg_of_add_eq_zero_left (ins_cancel x y (con n α B))]
  abel

end SymbolComplex.Cohom

end QINilpotent.PaperII
