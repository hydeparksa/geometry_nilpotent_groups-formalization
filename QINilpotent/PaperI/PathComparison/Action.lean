module

public import QINilpotent.PaperI.PathComparison.Lift

/-! Compare the entire action on the stable subspace before evaluating on a lift. -/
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

theorem Approximation.action (P : IntrinsicPath V D x) :
    Match μ D.size 2 ε
      (fun i ω => actOn E (pairing V T q) (read₂ V T (x i ω)))
      (fun i ω => restrictAct Z ρ (B i ω)) := by
  apply A.second T P _ (L.short₂.linear (restrictAct Z ρ))
  intro i
  filter_upwards [L.law₂ i] with ω h
  apply LinearMap.ext
  intro u
  change D.defect B i ω (ρ u) = (1/2 : ℝ) • pairing V T q u.val
    (beta V T (D.before s i ω).val (D.after s i ω).val)
  rw [h]
  exact congrArg ((1/2 : ℝ) • ·) ((desc u (D.before s i ω) (D.after s i ω)).trans
    (read _ u.property _ _))

theorem Approximation.evaluation (P : IntrinsicPath V D x) (σ : J →ₗ[ℝ] E)
    (right : ∀ v, ρ (σ v) = v) :
    Match μ D.size 2 ε (fun i ω => restrictAct Z σ
      (actOn E (pairing V T q) (read₂ V T (x i ω)))) B := by
  have g := (A.action T ρ L read desc P).linear (restrictAct Z σ)
  have he : (fun i ω => restrictAct Z σ (restrictAct Z ρ (B i ω))) = B := by
    funext i ω
    apply LinearMap.ext
    intro v
    exact congrArg (B i ω) (right v)
  rw [he] at g
  exact g

end QINilpotent.PaperI.Detection
