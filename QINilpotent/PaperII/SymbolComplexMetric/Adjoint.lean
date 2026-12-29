module

public import QINilpotent.PaperII.SymbolComplexMetric.Forms

/-! Compatibility of adjoints with the complex horizontal, homological and adjoint actions. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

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
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}

theorem RealPair.acts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : RealPair E) (D : (V →L[ℝ] V) →ₗ[ℝ] End ℝ E)
    (h : ∀ X x y, B.b (D X x) y = B.b x (D (X†) y))
    (X : Vec (V →L[ℝ] V)) (x y : Vec E) :
    B.h (base₂ D X x) y = B.h x (base₂ D (starOp X) y) := by
  induction X using vec_induction with
  | add v w p q =>
    rw [map_add,LinearMap.add_apply,B.h_add,LinearMap.add_apply,p,q,starOp_add,map_add,
      LinearMap.add_apply,map_add]
  | mul t v p =>
    rw [map_smul,LinearMap.smul_apply,B.h_smul,LinearMap.smul_apply,p,starOp_smul,map_smul,
      LinearMap.smul_apply,map_smul]
  | real v =>
    rw [base₂_inc,starOp_inc,base₂_inc]
    induction x using vec_induction with
    | add x z p q =>
      rw [map_add,B.h_add,LinearMap.add_apply,p,q,B.h_add,LinearMap.add_apply]
    | mul t x p =>
      rw [map_smul,B.h_smul,LinearMap.smul_apply,p,B.h_smul,LinearMap.smul_apply]
    | real x =>
      rw [base_inc]
      induction y using vec_induction with
      | real y => rw [base_inc,B.h_inc,B.h_inc,h]
      | add y z p q => rw [map_add,p,q,map_add,map_add]
      | mul t y p => rw [map_smul,p,map_smul,map_smul]

theorem dv_adj (H : Stratified e D i c) (X : Vec (V →L[ℝ] V)) (x y : Vec V) :
    (euclid V).h (dv H X x) y = (euclid V).h x (dv H (starOp X) y) :=
  (euclid V).acts (diffV (fullGroup H.horizontal)).d
    (fun A _ _ => (ContinuousLinearMap.adjoint_inner_right A _ _).symm) X x y

theorem dm_adj (R : Cohomology H n q M) (X : Vec (V →L[ℝ] V)) (x y : Vec M) :
    (euclid M).h (dm R X x) y = (euclid M).h x (dm R (starOp X) y) := by
  apply (euclid M).acts (diffM (closed_full H) R.ρ).d
  intro A u v
  change ⟪R.ρ.d A u,v⟫ = ⟪u,R.ρ.d (A†) v⟫
  rw [R.ρ.d_adj,ContinuousLinearMap.adjoint_inner_right]

theorem comm_adj (X Y Z : Vec (V →L[ℝ] V)) :
    (hilbert V).h (comm V X Y) Z = (hilbert V).h Y (comm V (starOp X) Z) :=
  (hilbert V).acts br frob_br X Y Z

theorem starOp_mem (h : ClosedGroup G₀) (p : PolarGroup G₀) (v : X' ∈ semisimpleC G₀) :
    starOp X' ∈ semisimpleC G₀ := by
  refine sub_induction (motive := fun Z => starOp Z ∈ semisimpleC G₀) v ?_ ?_ ?_
  · intro X m
    rw [starOp_inc]
    exact mem_inc.mpr ((stable_alg h p).derived_stable m)
  · intro X Y a b
    rw [starOp_add]
    exact Submodule.add_mem _ a b
  intro t X a
  rw [starOp_smul]
  exact Submodule.smul_mem _ _ a

end SymbolComplex

end QINilpotent.PaperII
