module

public import QINilpotent.PaperII.SymbolComplexRoot.Coroot

/-! A root which really lowers the top line pairs positively with its highest weight. -/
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

theorem scalar_action (μ : ι → ℝ) (a : X' ∈ K.cartan) :
    ∃ t : ℂ, ∀ x, Eig K.hor μ x → dv H X' x = t • x := by
  induction a using Submodule.span_induction with
  | mem Z z =>
    obtain ⟨i,rfl⟩ := z
    exact ⟨μ i,fun x k => k i⟩
  | zero => exact ⟨0,fun _ _ => by rw [map_zero,LinearMap.zero_apply,zero_smul]⟩
  | add X Y _ _ r s =>
    obtain ⟨u,h⟩ := r
    obtain ⟨v,k⟩ := s
    exact ⟨u+v,fun x m => by rw [map_add,LinearMap.add_apply,h _ m,k _ m,add_smul]⟩
  | smul a X _ r =>
    obtain ⟨u,h⟩ := r
    exact ⟨a*u,fun x m => by rw [map_smul,LinearMap.smul_apply,h _ m,smul_smul]⟩

include p h in
theorem At.mark (a : K.At (-β) X') (v : 0 < β K.dir) (t : K.Maximal μ)
    (u : Eig K.hor μ u') (n : dv H X' u' ≠ 0) : K.Mark μ β := by
  have x : X' ≠ 0 := fun r => n (by rw [r,map_zero,LinearMap.zero_apply])
  have y : u' ≠ 0 := fun r => n (by rw [r,map_zero])
  obtain ⟨r,k⟩ := scalar_action μ (a.coroot_mem p h)
  let B := euclid V
  have m := a.star p h
  rw [neg_neg] at m
  have z := (diffV _).leibnizC (mem_algebra (closed_full H) m.1)
    (mem_algebra (closed_full H) a.1) u'
  change dv H (starOp X') (dv H X' u') =
    dv H X' (dv H (starOp X') u') + dv H (comm V (starOp X') X') u' at z
  rw [m.raise_zero v t u,map_zero,zero_add] at z
  let s := (2 : ℝ) / norm2 (rootH X') * (norm2 X')⁻¹ *
    (B.h (dv H X' u') (dv H X' u')).re / (B.h u' u').re
  have hs : 0 < s :=
    div_pos (mul_pos (mul_pos (div_pos (by norm_num) ((hilbert V).h_pos (a.root_ne x v)))
      (inv_pos.mpr ((hilbert V).h_pos x))) (B.h_pos n)) (B.h_pos y)
  have f : (s : ℂ) = r := by
    have d := congrArg (B.h u') (k _ u)
    rw [coroot] at d
    nth_rw 2 [rootH] at d
    rw [map_smul (dv H),LinearMap.smul_apply,map_smul (dv H),LinearMap.smul_apply,
      ← z,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at d
    unfold s
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_inv,Complex.ofReal_ofNat,Complex.conj_eq_iff_re.mp (B.h_sym _ _),
      Complex.conj_eq_iff_re.mp (B.h_sym _ _),div_eq_iff (B.h_ne y),mul_assoc]
    rw [show B.h (dv H X' u') _ = _ from dv_adj H X' _ _]
    exact d
  exact ⟨⟨v,_,x,a⟩,_,x,a,s,hs,fun x e => by rw [f,k _ e]⟩

end ChamberC

end SymbolComplex

end QINilpotent.PaperII
