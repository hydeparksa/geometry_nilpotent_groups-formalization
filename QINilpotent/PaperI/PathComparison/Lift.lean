module

public import QINilpotent.PaperI.PathComparison.Second

/-! The two exact laws for the lift of a first path. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    {V : Piece N (second N) U} (T : Piece (second N) (third N) W) {q : H →ₗ[ℝ] Z}
    {C : Submodule ℝ U}
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Bisection μ I} {x : I → Ω → H}
    {E : Submodule ℝ U} {s : I → Ω → E} {ε : ℝ}
variable {J : Type*} [AddCommGroup J] [Module ℝ J] {t : Triple J Z}
    {a : I → Ω → J} {B : I → Ω → J →ₗ[ℝ] Z} {z : I → Ω → Z}

structure CubicPath (t : Triple J Z) (D : Bisection μ I) (a : I → Ω → J)
    (B : I → Ω → J →ₗ[ℝ] Z) (z : I → Ω → Z) : Prop where
  short₂ : LocalGrowth μ D.size B
  short₃ : LocalGrowth μ D.size z
  law₂ : ∀ i, ∀ᵐ ω ∂μ, ∀ v, D.defect B i ω v =
    (1/2 : ℝ) • t.T v (D.before a i ω) (D.after a i ω)
  law₃ : ∀ i, ∀ᵐ ω ∂μ, D.defect z i ω =
    cubicTerm t (LinearMap.id.flip) (D.before a i ω) (D.after a i ω)
      (D.before B i ω) (D.after B i ω)

theorem CubicPath.congr (L : CubicPath t D a B z) {b : I → Ω → J}
    (eq : ∀ i, a i =ᵐ[μ] b i) : CubicPath t D b B z := by
  have he (i : I) : ∀ᵐ ω ∂μ, D.before a i ω = D.before b i ω ∧
      D.after a i ω = D.after b i ω :=
    (eq (D.left i)).and ((D.mp i).quasiMeasurePreserving.ae (eq (D.right i)))
  refine ⟨L.short₂,L.short₃,fun i => ?_,fun i => ?_⟩
  · filter_upwards [L.law₂ i,he i] with ω h e
    simpa only [e.1,e.2] using h
  · filter_upwards [L.law₃ i,he i] with ω h e
    simpa only [e.1,e.2] using h

noncomputable def actOn (E : Submodule ℝ U) (m : U →ₗ[ℝ] W →ₗ[ℝ] Z) :
    W →ₗ[ℝ] E →ₗ[ℝ] Z := m.flip.compl₂ E.subtype

noncomputable def restrictAct (Z : Type*) [AddCommGroup Z] [Module ℝ Z] {R : Type*} [AddCommGroup R] [Module ℝ R] (ρ : R →ₗ[ℝ] J) :
    (J →ₗ[ℝ] Z) →ₗ[ℝ] R →ₗ[ℝ] Z := (LinearMap.llcomp ℝ R J Z).flip ρ

end QINilpotent.PaperI.Detection
