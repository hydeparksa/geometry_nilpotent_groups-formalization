module

public import QINilpotent.PaperII.SymbolComplexMetric.Diagonal
public import QINilpotent.PaperII.SymbolComplexOrder.Root

/-! The complex adjoint on horizontal operators and the two Hermitian pairings. -/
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

noncomputable def euclid (M : Type*) [NormedAddCommGroup M] [InnerProductSpace ℝ M] :
    RealPair M where
  b := LinearMap.mk₂ ℝ (fun x y => ⟪x,y⟫)
    inner_add_left (fun _ _ _ => real_inner_smul_left _ _ _)
    inner_add_right (fun _ _ _ => real_inner_smul_right _ _ _)
  swap := fun x y => real_inner_comm _ _
  pos := fun x v => by
    change 0 < ⟪x,x⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr v)

noncomputable def hilbert (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : RealPair (V →L[ℝ] V) where
  b := frob
  swap := frob_symm
  pos := fun _ h => frob_pos h

noncomputable def adjR (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : End ℝ (V →L[ℝ] V) where
  toFun := fun X => X†
  map_add' _ _ := map_add _ _ _
  map_smul' t X := adj_smul t X

noncomputable def starOp (X : Vec (V →L[ℝ] V)) := base (adjR V) (bar X)

theorem starOp_inc (X : V →L[ℝ] V) : starOp (inc X) = inc (X†) := by
  rw [starOp,bar_inc,base_inc]; rfl

theorem starOp_add (X Y : Vec (V →L[ℝ] V)) : starOp (X+Y) = starOp X + starOp Y := by
  rw [starOp,bar_add,map_add]; rfl

theorem starOp_smul (t : ℂ) (X : Vec (V →L[ℝ] V)) : starOp (t • X) = conj t • starOp X := by
  rw [starOp,bar_smul,map_smul]; rfl

theorem starOp_zero : starOp (0 : Vec (V →L[ℝ] V)) = 0 := by
  rw [starOp,bar,map_zero,map_zero,map_zero,map_zero,smul_zero,sub_zero,map_zero]

theorem starOp_starOp (X : Vec (V →L[ℝ] V)) : starOp (starOp X) = X := by
  induction X using vec_induction with
  | real v => rw [starOp_inc,starOp_inc,ContinuousLinearMap.adjoint_adjoint]
  | add v w p q => rw [starOp_add,starOp_add,p,q]
  | mul t v p => rw [starOp_smul,starOp_smul,starRingEnd_self_apply,p]

theorem starOp_ne (v : X' ≠ 0) : starOp X' ≠ 0 :=
  fun p => v (by rw [← starOp_starOp X',p,starOp_zero])

theorem starOp_comm (X Y : Vec (V →L[ℝ] V)) :
    starOp (comm V X Y) = comm V (starOp Y) (starOp X) := by
  induction X using vec_induction with
  | add x y h k => rw [map_add,LinearMap.add_apply,starOp_add,h,k,starOp_add,map_add]
  | mul t x h => rw [map_smul,LinearMap.smul_apply,starOp_smul,h,starOp_smul,map_smul]
  | real x =>
    induction Y using vec_induction with
    | real y => rw [comm,base₂_inc,base_inc,starOp_inc,br_adj,starOp_inc,starOp_inc,base₂_inc,base_inc]
    | add x y h k => rw [map_add,starOp_add,h,k,starOp_add,map_add,LinearMap.add_apply]
    | mul t x h => rw [map_smul,starOp_smul,h,starOp_smul,map_smul,LinearMap.smul_apply]

end SymbolComplex

end QINilpotent.PaperII
