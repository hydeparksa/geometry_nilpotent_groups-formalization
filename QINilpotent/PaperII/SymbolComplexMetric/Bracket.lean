module

public import QINilpotent.PaperII.SymbolComplexMetric.Adjoint

/-! Complexification of the Jacobi identity and addition of roots. -/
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

omit [FiniteDimensional ℝ V] in
theorem comm_inc (X Y : V →L[ℝ] V) : comm V (inc X) (inc Y) = inc (br X Y) := by
  rw [comm,base₂_inc,base_inc]

omit [FiniteDimensional ℝ V] in
theorem comm_skew (X Y : Vec (V →L[ℝ] V)) : comm V X Y = - comm V Y X := by
  induction X using vec_induction with
  | add v w p q => rw [map_add,LinearMap.add_apply,p,q,map_add,neg_add]
  | mul t v p => rw [map_smul,LinearMap.smul_apply,p,map_smul,smul_neg]
  | real v =>
    induction Y using vec_induction with
    | real w => rw [comm_inc,comm_inc,br_skew,map_neg]
    | add z w p q => rw [map_add,p,q,map_add,LinearMap.add_apply,neg_add]
    | mul t w p => rw [map_smul,p,map_smul,LinearMap.smul_apply,smul_neg]

omit [FiniteDimensional ℝ V] in
theorem comm_jacobi (X Y Z : Vec (V →L[ℝ] V)) :
    comm V X (comm V Y Z) = comm V (comm V X Y) Z + comm V Y (comm V X Z) := by
  induction X using vec_induction with
  | add v w p q =>
    simp only [map_add,LinearMap.add_apply,p,q]
    abel
  | mul t v p => simp only [map_smul,LinearMap.smul_apply,p,smul_add]
  | real v =>
    induction Y using vec_induction with
    | add y w p q =>
      simp only [map_add,LinearMap.add_apply,p,q]
      abel
    | mul t w p => simp only [map_smul,LinearMap.smul_apply,p,smul_add]
    | real w =>
      induction Z using vec_induction with
      | add z a p q =>
        simp only [map_add,p,q]
        abel
      | mul t z p => simp only [map_smul,p,smul_add]
      | real z => simp only [comm_inc]; rw [br_jacobi,map_add]

namespace ChamberC

theorem At.bracket (a : K.At θ X') (b : K.At σ Y') :
    K.At (θ+σ) (comm V X' Y') := by
  refine ⟨semi_br (closed_full H) a.1 b.1,?_⟩
  intro t
  change comm V (K.axis t) (comm V X' Y') = _
  rw [comm_jacobi,show comm V (K.axis t) X' = _ from a.2 t,
    show comm V (K.axis t) Y' = _ from b.2 t,map_smul,LinearMap.smul_apply,map_smul,
    ← add_smul,Pi.add_apply,Complex.ofReal_add]

def Hermitian (K : ChamberC H ι) := ∀ t, starOp (K.axis t) = K.axis t

theorem At.star (a : K.At θ X') (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian) :
    K.At (-θ) (starOp X') := by
  refine ⟨starOp_mem (closed_full H) p a.1,?_⟩
  intro t
  have v := congrArg starOp (show comm V (K.axis t) X' = _ from a.2 t)
  rw [starOp_comm,h t,starOp_smul,Complex.conj_ofReal] at v
  rw [adj,comm_skew,v,Pi.neg_apply,Complex.ofReal_neg,neg_smul]

theorem axes_commute (K : ChamberC H ι) (s t : ι) : comm V (K.axis s) (K.axis t) = 0 := by
  obtain ⟨f⟩ := K.diagonal.frame
  apply dv_injective H
  apply f.basis.ext
  intro j
  have r := (diffV _).leibnizC (K.in_alg s) (K.in_alg t) (f.basis j)
  change K.hor s (K.hor t (f.basis j)) =
    K.hor t (K.hor s (f.basis j)) + dv H (comm V (K.axis s) (K.axis t)) (f.basis j) at r
  rw [f.eig j t,f.eig j s,map_smul,map_smul,f.eig j t,f.eig j s,smul_comm] at r
  rw [map_zero,LinearMap.zero_apply]
  exact add_left_cancel (r.symm.trans (add_zero _).symm)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
