module

public import QINilpotent.PaperII.SymbolPresentationDescent.Target
public import QINilpotent.PaperII.SymbolPresentationDescent.Comparison

/-! Descent of equivariant complex Lie maps through marked defining relations. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex.Presentation
open SymbolTest Forms Homology Neutral Weak Variation Adapted MatrixGroup Roots Orbit
open QINilpotent.PaperII.Span Strings Diagram Retract Parabolic Representation
open scoped TensorProduct ComplexConjugate RealInnerProductSpace InnerProduct ContDiff

universe uv
variable {G L : Type*} {V : Type uv} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} {j k r q : ℕ}
    {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [FiniteDimensional ℝ M]
    {X' Y' : Vec (V →L[ℝ] V)}
variable {ι : Type*} {σ θ κ δ ν μ : ι → ℝ}
variable {K : ChamberC H ι} {ρ : Dual ℂ (Vec V)} {R : Cohomology H 1 q M}
variable {T U : Submodule ℝ (V →L[ℝ] V)} {Y : T}
    {β γ : Axes (fullGroup H.horizontal) T U → ℝ}
variable {η : Axes (fullGroup H.horizontal) T U → ℝ}
open Stratified
variable {f g z : Free (Vec V)}
variable {x y : Vec V}

variable {W : Type*} [LieRing W] [LieAlgebra ℂ W]
    {φ : Vec V →ₗ[ℂ] W} {A : End ℂ W}


variable (a : Absolute H) (r₀ : Target H φ)
include a r₀

theorem descent (p : PolarGroup (fullGroup H.horizontal)) (b : K.Hermitian)
    (h : K.Highest μ ρ) (w : Eig K.hor μ x) (n : x ≠ 0)
    (test : ∀ q θ, Highest K q θ → ∀ f, Formula K μ x q (q • μ - θ) f → lift φ f = 0) :
    Extends H φ :=
  extends_iff.mpr (ideal_le a r₀.stable r₀.withoutFixed p b h w n
    (fun q θ t => Submodule.span_le.mpr fun f u => LieHom.mem_ker.mpr (test q θ t f u)))

section
variable [IsIsometricSMul G G] (d : Aligned H Y U) (bad : ¬ globalAffinity D)
    (h : d.K.Highest η ρ) (w : Eig d.K.hor η x) (n : x ≠ 0)
include bad h w n

theorem simple_descent (b : Full H k) (t : Required d.K η x k (ideal H).toSubmodule)
    (u : Required d.K η x k (lift φ).ker.toSubmodule) : Extends H φ :=
  extends_iff.mpr (simple_ideal_le a r₀.stable r₀.withoutFixed d bad h w n b t u)

theorem quadratic_descent (t : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z → bracketC e (base i x) (base i (dv H Z x)) = 0)
    (u : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z → ⁅φ x,φ (dv H Z x)⁆ = 0) : Extends H φ := by
  refine simple_descent a r₀ d bad h w n (full_one H) ?_ ?_
  · intro δ s m Z l
    exact mem_ideal.mpr ((adjoint_two H x Z).trans (t δ s m Z l))
  intro δ s m Z l
  apply LieHom.mem_ker.mpr
  rw [adjoint_succ,adjoint_zero,LieHom.map_lie,lift_generator,lift_generator,u δ s m Z l]

theorem cubic_descent (b : Full H 2) (t : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z →
      bracketC e (base i x) (bracketC e (base i x) (base i (dv H Z x))) = 0)
    (u : ∀ δ, d.K.Simple δ → d.K.Mark η δ →
      ∀ Z, d.K.At (-δ) Z → ⁅φ x,⁅φ x,φ (dv H Z x)⁆⁆ = 0) : Extends H φ := by
  refine simple_descent a r₀ d bad h w n b ?_ ?_
  · intro δ s m Z l
    exact mem_ideal.mpr ((adjoint_three H x Z).trans (t δ s m Z l))
  intro δ s m Z l
  apply LieHom.mem_ker.mpr
  rw [adjoint_succ,adjoint_succ,adjoint_zero,LieHom.map_lie,LieHom.map_lie,lift_generator,
    lift_generator,u δ s m Z l]

end

end SymbolComplex.Presentation

end QINilpotent.PaperII
