module

public import QINilpotent.PaperII.SymbolComplexTraceRoots.Normal
public import QINilpotent.PaperII.Strings.Integrality

/-! The real root string computation applies to the complex adjoint representation. -/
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

noncomputable def adjoint (X : Vec (V →L[ℝ] V)) : End ℝ (Vec (V →L[ℝ] V)) :=
  (comm V X).restrictScalars ℝ

omit [FiniteDimensional ℝ V]

theorem adjoint_apply (X Y : Vec (V →L[ℝ] V)) : adjoint X Y = comm V X Y := rfl

theorem adjoint_product (X Y Z : Vec (V →L[ℝ] V)) :
    adjoint X (adjoint Y Z) = adjoint Y (adjoint X Z) + adjoint (comm V X Y) Z := by
  rw [add_comm]
  exact comm_jacobi X Y Z

theorem adjoint_scale (t : ℝ) (X Y : Vec (V →L[ℝ] V)) :
    adjoint (t • X) Y = t • adjoint X Y := by
  rw [cast_smul,cast_smul,adjoint_apply,adjoint_apply,map_smul,LinearMap.smul_apply]

theorem comm_scale (t : ℝ) (X Y : Vec (V →L[ℝ] V)) : comm V (t • X) Y = t • comm V X Y :=
  adjoint_scale _ _ _

theorem scale_comm (t : ℝ) (X Y : Vec (V →L[ℝ] V)) : comm V X (t • Y) = t • comm V X Y :=
  (adjoint X).map_smul t Y

theorem string (a : comm V Y' X' = Z') (b : comm V Z' X' = -(2 : ℝ) • X')
    (c : comm V Z' Y' = (2 : ℝ) • Y') : Ladder (adjoint X') (adjoint Y') (adjoint Z') where
  ef u := by rw [adjoint_product,a]
  hf u := by rw [adjoint_product,b,adjoint_scale,neg_smul,sub_eq_add_neg]
  he u := by rw [adjoint_product,c,adjoint_scale]

end TraceRoots

end SymbolComplex

end QINilpotent.PaperII
