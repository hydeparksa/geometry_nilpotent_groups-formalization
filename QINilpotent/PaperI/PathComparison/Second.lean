module

public import QINilpotent.PaperI.PathComparison.Compare

/-! A comparison of all linear readings of the second layer at once. -/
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

structure Approximation (V : Piece N (second N) U) (D : Bisection μ I) (x : I → Ω → H)
    (E : Submodule ℝ U) (ε : ℝ) (s : I → Ω → E) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/5
  cost : Growth μ D.size 1 s
  error : Growth μ D.size (1-ε) (fun i ω => V.p (x i ω) - (s i ω).val)

namespace Approximation
variable (A : Approximation V D x E ε s) (P : IntrinsicPath V D x)
include A P

theorem first : Match μ D.size 1 ε (fun i ω => V.p (x i ω)) (fun i ω => (s i ω).val) :=
  ⟨P.first,A.cost.linear E.subtype,A.error⟩

theorem second [FiniteDimensional ℝ U] {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : W →ₗ[ℝ] F) {y : I → Ω → F} (b : LocalGrowth μ D.size y)
    (k : ∀ i, ∀ᵐ ω ∂μ, D.defect y i ω =
      (1/2 : ℝ) • M (beta V T (D.before s i ω).val (D.after s i ω).val)) :
    Match μ D.size 2 ε (fun i ω => M (read₂ V T (x i ω))) y := by
  have g := (P.second_growth T).linear M
  refine Match.of_left g A.pos.le (D.compare (by linarith [A.small]) g.short b ?_)
  have l := A.first P
  have n := (((l.before.bilinear l.after (beta V T)).linear M).diff.scale (1/2)).raise
    (by norm_num : (1:ℝ) + 1 - ε ≤ 2 - ε)
  apply n.congr
  intro i
  filter_upwards [P.second_law T i,k i] with ω h e
  have t : D.defect (fun j u => M (read₂ V T (x j u))) i ω =
      M (D.defect (fun j u => read₂ V T (x j u)) i ω) := by
    simp only [Bisection.defect,Bisection.before,Bisection.after,map_sub,map_add]
  rw [t,h,e,map_smul,smul_sub]
  rfl

end Approximation

end QINilpotent.PaperI.Detection
