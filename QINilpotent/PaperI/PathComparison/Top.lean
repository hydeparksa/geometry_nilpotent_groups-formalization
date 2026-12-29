module

public import QINilpotent.PaperI.PathComparison.Leading

/-! Bisection of the difference of the two top readings. -/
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
variable {J : Type*} [AddCommGroup J] [Module ℝ J] {t : Triple J Z}
    {a : I → Ω → J} {B : I → Ω → J →ₗ[ℝ] Z} {z : I → Ω → Z}
variable [FiniteDimensional ℝ U] (A : Approximation V D x E ε s) (ρ : E →ₗ[ℝ] J)
    (L : CubicPath t D (fun i ω => ρ (s i ω)) B z)
    (read : Reads (tensor V q) (beta V T) (pairing V T q) E)
    (desc : ∀ u v w : E, t.T (ρ u) (ρ v) (ρ w) = (tensor V q).T u v w)
include A L read desc

theorem Approximation.top [FiniteDimensional ℝ H] (P : SlowPath V q C D x) :
    Growth μ D.size (3-ε) (fun i ω => z i ω - q (x i ω)) := by
  apply Growth.reverse
  apply D.compare (by linarith [A.small]) (P.short.linear q) L.short₃
  have g := (P.cubic_error T).raise (by linarith [A.small] : (28/10:ℝ) ≤ 3-ε)
  apply (g.add (A.leading T ρ L read desc P.toIntrinsicPath)).congr
  intro i
  filter_upwards with ω
  exact sub_add_sub_cancel _ _ _

end QINilpotent.PaperI.Detection
