module

public import QINilpotent.PaperI.PathComparison.Mixed

/-! After changing the first path, every leading term retains the same saving. -/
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

set_option maxHeartbeats 600000 in
theorem Approximation.leading (P : IntrinsicPath V D x) :
    Growth μ D.size (3-ε) (fun i ω =>
      let u := D.before x i ω
      let v := D.after x i ω
      cubicTerm (tensor V q) (pairing V T q) (V.p u) (V.p v) (read₂ V T u) (read₂ V T v) -
        D.defect z i ω) := by
  have b := A.action T ρ L read desc P
  have w := P.second_growth T
  have m := matched_pair (D := D) (v := D.before (fun i ω => V.p (x i ω))) (B := D.after B)
    ρ (pairing V T q) A.cost.before A.error.before w.after b.after
  have n := matched_pair (D := D) (v := D.after (fun i ω => V.p (x i ω))) (B := D.before B)
    ρ (pairing V T q) A.cost.after A.error.after w.before b.before
  have f := A.first P
  have l := matched_triple (D := D) (s₁ := D.before s) (s₂ := D.before s) (s₃ := D.after s)
    ρ _ _ desc f.before f.before f.after
  have r := matched_triple (D := D) (s₁ := D.after s) (s₂ := D.before s) (s₃ := D.after s)
    ρ _ _ desc f.after f.before f.after
  apply (((m.sub n).scale (1/2)).add ((l.sub r).scale (1/12))).congr
  intro i
  filter_upwards [L.law₃ i] with ω h
  dsimp only
  rw [h]
  simp only [cubicTerm,LinearMap.flip_apply,LinearMap.id_apply,
    Bisection.before,Bisection.after,smul_sub]
  abel

end QINilpotent.PaperI.Detection
