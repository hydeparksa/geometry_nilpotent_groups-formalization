module

public import QINilpotent.PaperII.SymbolComplexRoot.Metric

/-! The root spaces are lines. Orthogonal vectors in a common root space would force a positive squared norm to be nonpositive. -/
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
namespace ChamberC
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    (p : PolarGroup (fullGroup H.horizontal)) (h : K.Hermitian)

theorem root_inner_nonpos {X Y : Vec (V →L[ℝ] V)} (n : X ≠ 0) (m : Y ≠ 0)
    (z : comm V (starOp X) Y = 0) : ((hilbert V).h (rootH Y) (rootH X)).re ≤ 0 := by
  let B := hilbert V
  have t := B.h_nonneg (comm V X Y)
  rw [show B.h (comm V X Y) _ = _ from comm_adj X Y _,comm_jacobi,z,map_zero,add_zero,
    comm_skew (comm V (starOp X) X),map_neg] at t
  have e : B.h Y (comm V Y (comm V (starOp X) X)) =
      B.h (comm V (starOp Y) Y) (comm V (starOp X) X) := by
    rw [show B.h (comm V (starOp Y) Y) _ = _ from comm_adj _ _ _,starOp_starOp]
  rw [e,Complex.neg_re,neg_nonneg] at t
  rw [rootH,rootH,RealPair.h_smul,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,
    map_inv₀,Complex.conj_ofReal,← Complex.ofReal_inv,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (B.h_pos m).le)
    (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (B.h_pos n).le) t)

include p h

theorem At.orth_zero (a : K.At (-β) X') (b : K.At (-β) Y') (n : X' ≠ 0)
    (v : 0 < β K.dir) (t : (hilbert V).h X' Y' = 0) : Y' = 0 := by
  by_contra m
  have z : comm V (starOp X') Y' = 0 :=
    cartan_ext (a.cross p h b) K.cartan.zero_mem fun i => by
      rw [a.inner_cross i,t,mul_zero,map_zero]
  have u := root_inner_nonpos n m z
  rw [← a.root_eq p h b n m] at u
  exact ((hilbert V).h_pos (a.root_ne n v)).not_ge u

theorem At.line (a : K.At (-β) X') (b : K.At (-β) Y') (n : X' ≠ 0)
    (v : 0 < β K.dir) : ∃ t : ℂ, Y' = t • X' := by
  let t := (hilbert V).h X' Y' / (hilbert V).h X' X'
  have r : K.At (-β) (Y' - t • X') := by
    refine ⟨Submodule.sub_mem _ b.1 (Submodule.smul_mem _ _ a.1),fun i => ?_⟩
    rw [map_sub,map_smul,b.2 i,a.2 i,smul_sub,smul_comm]
  refine ⟨t,sub_eq_zero.mp (a.orth_zero p h r n v ?_)⟩
  rw [map_sub,map_smul,smul_eq_mul,show t = _ / _ from rfl,div_mul_cancel₀ _ ((hilbert V).h_ne n),
    sub_self]

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
