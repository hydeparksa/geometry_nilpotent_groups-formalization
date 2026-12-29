module

public import QINilpotent.PaperII.SymbolComplexRoot.Bracket

/-! Coroot normalisation and the meaning of a positive mark on the highest horizontal line. -/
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

noncomputable def coroot (X : Vec (V →L[ℝ] V)) :=
  ((2 : ℂ) / norm2 (rootH X)) • rootH X

def Mark (K : ChamberC H ι) (μ β : ι → ℝ) :=
  β ∈ K.positiveRoots ∧ ∃ X ≠ 0, K.At (-β) X ∧ ∃ r : ℝ, 0 < r ∧
    ∀ x, Eig K.hor μ x → dv H (coroot X) x = (r : ℂ) • x

theorem At.metric_value (a : K.At (-β) X') (n : X' ≠ 0) (m : Y' ∈ K.cartan) :
    comm V X' Y' = (hilbert V).h (rootH X') Y' • X' := by
  induction m using Submodule.span_induction with
  | mem Z z =>
    obtain ⟨i,rfl⟩ := z
    rw [comm_skew,show comm V (K.axis i) X' = _ from a.2 i,Pi.neg_apply,Complex.ofReal_neg,
      neg_smul,neg_neg,← RealPair.h_sym,a.root_value n,Complex.conj_ofReal]
  | zero => rw [map_zero,map_zero,zero_smul]
  | add X Y _ _ r s => rw [map_add,map_add,r,s,add_smul]
  | smul t X _ r => rw [map_smul,map_smul,r,smul_eq_mul,smul_smul]

include p h in
theorem At.coroot_eval (a : K.At (-β) X') (n : X' ≠ 0) (v : 0 < β K.dir) :
    comm V (coroot X') X' = (-2 : ℂ) • X' := by
  have t := (hilbert V).h_ne (a.root_ne n v)
  rw [coroot,map_smul,LinearMap.smul_apply,comm_skew (rootH X') X',
    a.metric_value n (a.cartan p h),norm2_eq,smul_neg,smul_smul,div_mul_cancel₀ _ t,neg_smul]

include p h in
theorem At.coroot_mem (a : K.At (-β) X') : coroot X' ∈ K.cartan :=
  K.cartan.smul_mem _ (a.cartan p h)

include p h in
theorem At.coroot_eq (a : K.At (-β) X') (b : K.At (-β) Y') (n : X' ≠ 0) (m : Y' ≠ 0) :
    coroot X' = coroot Y' := by
  rw [coroot,coroot,a.root_eq p h b n m]

theorem At.raise_zero (a : K.At β X') (l : 0 < β K.dir)
    (t : K.Maximal μ) (k : Eig K.hor μ u') : dv H X' u' = 0 := by
  by_contra v
  exact (t _ ⟨_,v,a.shift k⟩).not_gt (lt_add_of_pos_right _ l)

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
