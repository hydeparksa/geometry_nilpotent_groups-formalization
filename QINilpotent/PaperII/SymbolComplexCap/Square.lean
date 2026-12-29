module

public import QINilpotent.PaperII.SymbolComplexOrder.Homology
public import QINilpotent.PaperII.SymbolLossIdeal.Point

/-! Contraction squares to zero on complex chains. In degree one every chain is a cycle. -/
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
    {A : L →L[ℝ] L} {X Y : V →L[ℝ] V}
variable {x' y' : Vec L} {u' v' : Vec V} {C' : Vec (Chain L n)} {B' : Vec (Chain L (n+1))}
    {α : Dual ℂ (Vec L)} {ξ : Dual ℂ (Vec V)}
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
variable {S : Submodule ℂ (M →ₗ[ℝ] ℂ)} {P : Gauge H n} {l : Dual ℂ (Vec M)}
variable {C₀ : Vec (Chain L 0)} {C₁ : Vec (Chain L 1)} {B₂ : Vec (Chain L 2)}
    {C₃ : Vec (Chain L 3)}

theorem con_zero (α : Dual ℂ (Vec L)) (x : Vec L) (C : Vec (Chain L 0)) :
    con 0 α (ins 0 x C) = α x • C := by
  induction α using dual_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,p,q,LinearMap.add_apply,add_smul]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,p,LinearMap.smul_apply,smul_assoc]
  | real v =>
    induction x using vec_induction with
    | add z x p q => rw [map_add,LinearMap.add_apply,map_add,p,q,map_add,add_smul]
    | mul t x p => rw [map_smul,LinearMap.smul_apply,map_smul,p,map_smul,smul_assoc]
    | real x =>
      rw [con_co,ins_inc,co_inc,← cast_smul]
      induction C using vec_induction with
      | real B => rw [base_inc,base_inc,SymbolLoss.cap_zero,map_smul]; rfl
      | add A B p q => rw [map_add,map_add,p,q,smul_add]
      | mul t B p => rw [map_smul,map_smul,p,smul_comm]

theorem con_square (α : Dual ℂ (Vec L)) (C : Vec (Chain L (n+2))) :
    con n α (con (n+1) α C) = 0 := by
  induction n with
  | zero =>
    suffices ((con 0 α).comp (con 1 α)).ker = ⊤ from
      LinearMap.congr_fun (LinearMap.ker_eq_top.mp this) C
    apply ins_top
    intro x C
    rw [LinearMap.mem_ker,LinearMap.comp_apply,eq_sub_of_add_eq (con_ins α x C),map_sub,map_smul,
      con_zero,sub_self]
  | succ n ih =>
    suffices ((con (n+1) α).comp (con (n+2) α)).ker = ⊤ from
      LinearMap.congr_fun (LinearMap.ker_eq_top.mp this) C
    apply ins_top
    intro x C
    rw [LinearMap.mem_ker,LinearMap.comp_apply,eq_sub_of_add_eq (con_ins α x C),map_sub,map_smul,
      eq_sub_of_add_eq (con_ins α x _),ih,map_zero,sub_zero,sub_self]

omit [FiniteDimensional ℝ V] in
theorem bd_one (H : Stratified e D i c) (C : Vec (Chain L 1)) : bd H 0 C = 0 := by
  rw [bd,base_ker]
  exact ⟨(cycle_iff H).mp (SymbolLoss.point_cycle H _),(cycle_iff H).mp (SymbolLoss.point_cycle H _)⟩

end SymbolComplex

end QINilpotent.PaperII
