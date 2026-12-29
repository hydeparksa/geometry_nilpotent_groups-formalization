module

public import QINilpotent.PaperII.SymbolComplexDuality.Coroot

/-! The invariant complex trace form in arbitrary Cartan coordinates. -/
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
variable {E F J : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup J] [Module ℝ J]
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {G₀ : Subgroup (V ≃ₗ[ℝ] V)} {u₀ : (V →L[ℝ] V) → End ℝ E}
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H n q M}
namespace TraceRoots
variable {β γ : ι → ℝ} {Z' : Vec (V →L[ℝ] V)}
    {A' : Spectrum K.hor}

noncomputable def traceForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Vec (V →L[ℝ] V) →ₗ[ℂ] Dual ℂ (Vec (V →L[ℝ] V)) :=
  (hilbert V).flat.toLinearMap.comp (transposeC V)

theorem traceForm_inc (X Y : V →L[ℝ] V) :
    traceForm V (inc X) (inc Y) = (tr (X*Y) : ℂ) := by
  change (hilbert V).flat (transposeC V (inc X)) (inc Y) = _
  rw [transposeC_inc,RealPair.flat_apply,RealPair.bil_inc]
  change ((frob (X†) Y : ℝ) : ℂ) = _
  rw [frob_eq,ContinuousLinearMap.adjoint_adjoint]

theorem traceForm_invariant (X Y Z : Vec (V →L[ℝ] V)) :
    traceForm V (comm V X Y) Z = traceForm V X (comm V Y Z) := by
  change (hilbert V).flat (transposeC V (comm V X Y)) Z = _
  rw [transposeC_comm,comm_bil,transposeC_transposeC]
  rfl

theorem traceForm_star_ne (v : X' ≠ 0) : traceForm V X' (starOp X') ≠ 0 := by
  have t := (hilbert V).h_ne (starOp_ne v)
  rw [RealPair.h,starOp,bar_base,bar_bar] at t
  exact t

theorem traceForm_eq (H : Stratified e D i c) (X Y : Vec (V →L[ℝ] V)) :
    traceForm V X Y = LinearMap.trace ℂ (Vec V) (dv H X * dv H Y) := by
  induction X using vec_induction with
  | add v w p t => rw [map_add,LinearMap.add_apply,map_add,add_mul,map_add,p,t]
  | mul s v p => rw [map_smul,LinearMap.smul_apply,map_smul,smul_mul_assoc,map_smul,p]
  | real v =>
    induction Y using vec_induction with
    | add z t p b => rw [map_add,map_add,mul_add,map_add,p,b]
    | mul s z p => rw [map_smul,map_smul,mul_smul_comm,map_smul,p]
    | real w =>
      rw [traceForm_inc,dv_inc,dv_inc]
      change _ = LinearMap.trace ℂ (Vec V) ((base v.toLinearMap).comp (base w.toLinearMap))
      rw [← base_comp,base,LinearMap.trace_baseChange]
      rfl

theorem traceForm_symm (X Y : Vec (V →L[ℝ] V)) : traceForm V X Y = traceForm V Y X := by
  induction X using vec_induction with
  | add x y a b => rw [map_add,LinearMap.add_apply,map_add,a,b]
  | mul t x a => rw [map_smul,LinearMap.smul_apply,map_smul,a]
  | real x =>
    induction Y using vec_induction with
    | add x y a b => rw [map_add,map_add,LinearMap.add_apply,a,b]
    | mul t x a => rw [map_smul,map_smul,LinearMap.smul_apply,a]
    | real y => rw [traceForm_inc,traceForm_inc,Roots.cyclic]

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
