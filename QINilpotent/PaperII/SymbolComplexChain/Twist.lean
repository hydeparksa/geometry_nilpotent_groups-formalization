module

public import QINilpotent.PaperII.SymbolComplexChain.Basic

/-! Contraction by a complex character anticommutes with the boundary. Insertion gives a contracting identity. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {n j k r q : ℕ}
    {x y : L} {u v : V} {C : Chain L n} {B : Chain L (n+1)}
    {a : V ≃ₗ[ℝ] V} {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}

theorem con_bd (H : Stratified e D i c) (ξ : Dual ℂ (Vec V)) (C : Vec (Chain L (n+2))) :
    con n (cov H ξ) (bd H (n+1) C) + bd H n (con (n+1) (cov H ξ) C) = 0 := by
  induction ξ using dual_induction with
  | real l =>
    rw [cov_co,con_co,con_co]
    induction C using vec_induction with
    | real v =>
      rw [bd,bd,base_inc,base_inc,base_inc,base_inc,← map_add]
      suffices cap (SymbolTest.axis H l.toContinuousLinearMap) n (boundaryMap H (n+1) v) +
          boundaryMap H n (cap (SymbolTest.axis H l.toContinuousLinearMap) (n+1) v) = 0 from
        (congrArg inc this).trans (map_zero _)
      rw [boundary_cap]
      exact ContinuousLinearMap.ext fun _ => neg_add_cancel _
    | add x y a b => rw [map_add,map_add,map_add,map_add,add_add_add_comm,a,b,add_zero]
    | mul t x a => rw [map_smul,map_smul,map_smul,map_smul,← smul_add,a,smul_zero]
  | add x y a b =>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm,a,b,add_zero]
  | mul t x a =>
    simp only [map_smul,LinearMap.smul_apply]
    rw [← smul_add,a,smul_zero]

theorem con_ins (α : Dual ℂ (Vec L)) (x : Vec L) (B : Vec (Chain L (n+1))) :
    con (n+1) α (ins (n+1) x B) + ins n x (con n α B) = α x • B := by
  induction α using dual_induction with
  | real l =>
    rw [con_co,con_co]
    induction x using vec_induction with
    | real u =>
      rw [ins_inc,ins_inc,co_inc,← cast_smul]
      induction B using vec_induction with
      | real v =>
        rw [base_inc,base_inc,base_inc,base_inc,← map_add,← map_smul]
        apply congrArg inc
        rw [cap_insert]
        exact ContinuousLinearMap.ext fun _ => sub_add_cancel _ _
      | add x y a b =>
        rw [map_add,map_add,map_add,map_add,add_add_add_comm,a,b,smul_add]
      | mul t x a =>
        rw [map_smul,map_smul,map_smul,map_smul,← smul_add,a,smul_comm]
    | add x y a b =>
      simp only [map_add,LinearMap.add_apply]
      rw [add_add_add_comm,a,b,add_smul]
    | mul t x a =>
      simp only [map_smul,LinearMap.smul_apply]
      rw [← smul_add,a,smul_assoc]
  | add x y a b =>
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm,a,b,add_smul]
  | mul t x a =>
    simp only [map_smul,LinearMap.smul_apply]
    rw [← smul_add,a,smul_assoc]

theorem con_ins_unit (h : α x' = 1) (z : con n α B' = 0) :
    con (n+1) α (ins (n+1) x' B') = B' := by
  have t := con_ins α x' B'
  rwa [h,one_smul,z,map_zero,add_zero] at t

theorem con_bd_ins (H : Stratified e D i c) (h : cov H ξ x' = 1)
    (z : con n (cov H ξ) B' = 0) (t : bd H n B' = 0) :
    con n (cov H ξ) (bd H (n+1) (ins (n+1) x' B')) = 0 := by
  have s := con_bd H ξ (ins (n+1) x' B')
  rwa [con_ins_unit h z,t,add_zero] at s

end SymbolComplex

end QINilpotent.PaperII
