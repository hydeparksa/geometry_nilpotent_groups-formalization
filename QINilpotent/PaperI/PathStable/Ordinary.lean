module

public import QINilpotent.PaperI.PathStable.Approximation

/-! Comparison of the ordinary second projection of the two logarithms. -/
@[expose] public section
namespace QINilpotent.PaperI.Detection
open Module Set
open Mark Scaling Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U W Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Z] [Module ℝ Z]
    {V : Piece N (Mark.second N) U} (T : Piece (Mark.second N) (third N) W) {q : H →ₗ[ℝ] Z}
    {C : Submodule ℝ U}
    {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {D : Bisection μ I} {x : I → Ω → H}
    {E : Submodule ℝ U} {s : I → Ω → E} {ε : ℝ}
variable {J : Type*} [AddCommGroup J] [Module ℝ J] (p : U →ₗ[ℝ] J)
    {f : I → Ω → J} (P : J →ₗ[ℝ] Image E p) (pr : ∀ a : Image E p, P a.val = a)
variable {D' : Type*} [AddCommGroup D'] [Module ℝ D']
    {γ : J →ₗ[ℝ] J →ₗ[ℝ] D'} {π₂ : W →ₗ[ℝ] D'} {y : I → Ω → D'}
    {B : I → Ω → Image E p →ₗ[ℝ] Z} {z : I → Ω → Z}

structure PairPath (γ : J →ₗ[ℝ] J →ₗ[ℝ] D') (D : Bisection μ I) (a : I → Ω → J)
    (y : I → Ω → D') : Prop where
  short : LocalGrowth μ D.size y
  law : ∀ i, ∀ᵐ ω ∂μ, D.defect y i ω =
    (1/2 : ℝ) • γ (D.before a i ω) (D.after a i ω)

variable {p} [FiniteDimensional ℝ U] (h : FirstData V D x E ε p f)
    (g : IntrinsicPath V D x)
include pr h g

theorem FirstData.ordinary (comp : ∀ u v, π₂ (beta V T u v) = γ (p u) (p v))
    (l : PairPath γ D (fun i ω => (P (f i ω)).val) y) :
    Match μ D.size 2 ε (fun i ω => π₂ (read₂ V T (x i ω))) y := by
  apply (h.approximation P pr g).second T g π₂ l.short
  intro i
  filter_upwards [l.law i] with ω e
  have adj (v : U) (b : J) : p (adjust p P v b).val = (P b).val :=
    congrArg Subtype.val (adjust_covers p P v b)
  rw [e,comp]
  simp only [Bisection.before,Bisection.after,adj]

end QINilpotent.PaperI.Detection
