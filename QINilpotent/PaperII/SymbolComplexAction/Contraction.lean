module

public import QINilpotent.PaperII.SymbolComplexAction.Variation

/-! The infinitesimal form of naturality of contraction. -/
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
variable {E J : Type*} [AddCommMonoid E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommMonoid J] [Module ℝ J] [Module.Finite ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}

theorem con_deriv (H : Stratified e D i c) (a : X ∈ alg (fullGroup H.horizontal))
    (l : Dual ℝ L) (B : Chain L (n+1)) :
    capR n l ((diffC H _).d X B) =
      capR n (l.comp ((diffL H).d X)) B + (diffC H _).d X (capR n l B) := by
  have t := ((diffC H _).atZero a B).map (capR n l)
  have s := (dual_tangent ((diffL H).atZero a) l).map ((capR n).flip B)
  have u := vary (F := fun t => actC H n (flow X t)) s ((diffC H _).atZero a)
  have v := t.same u fun t => cap_natural (extend H (flow X t)) l.toContinuousLinearMap B
  have p : actL H 1 = LinearMap.id := LinearMap.ext (oneL H)
  rw [flow_unit,oneC,p,LinearMap.comp_id] at v
  exact v

omit [FiniteDimensional ℝ L] in
theorem co_comp (l : Dual ℝ L) (A : End ℝ L) :
    (co l).comp (base A) = co (l.comp A) := by
  apply base_ext
  intro x
  rw [LinearMap.comp_apply,base_inc,co_inc,co_inc]
  rfl

theorem action_con (H : Stratified e D i c) (p : X' ∈ algebraC (fullGroup H.horizontal))
    (l : Dual ℂ (Vec L)) (B : Vec (Chain L (n+1))) :
    con n l (dc H _ X' B) =
      con n (l.comp (dl H X')) B + dc H _ X' (con n l B) := by
  refine sub_induction (motive := fun Z => con n l (dc H _ Z B) =
    con n (l.comp (dl H Z)) B + dc H _ Z (con n l B)) p ?_ ?_ ?_
  · intro X r
    rw [dc,dc,dl,Diff.dc_inc,Diff.dc_inc,Diff.dc_inc]
    induction l using dual_induction with
    | real l =>
      rw [co_comp,con_co,con_co]
      induction B using vec_induction with
      | real x =>
        simp only [base_inc,← map_add]
        exact congrArg inc (con_deriv H r l x)
      | add x y t u => simp only [map_add,t,u]; rw [add_add_add_comm]
      | mul t x v => simp only [map_smul,v,smul_add]
    | add x y t u =>
      simp only [LinearMap.add_comp,map_add,LinearMap.add_apply,t,u]
      rw [add_add_add_comm]
    | mul t x v => simp only [LinearMap.smul_comp,map_smul,LinearMap.smul_apply,v,smul_add]
  · intro X Y a b
    simp only [map_add,LinearMap.add_apply,LinearMap.comp_add,a,b]
    rw [add_add_add_comm]
  · intro t X a
    simp only [map_smul,LinearMap.smul_apply,LinearMap.comp_smul,a,smul_add]

end SymbolComplex

end QINilpotent.PaperII
