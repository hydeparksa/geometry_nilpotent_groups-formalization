module

public import QINilpotent.PaperI.PathStable.Ordinary

/-! The action and the top reading of the descended tensor. -/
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
variable {p} [FiniteDimensional ℝ U] [FiniteDimensional ℝ H] (h : FirstData V D x E ε p f)
    (g : SlowPath V q C D x)
    (read : Reads (tensor V q) (beta V T) (pairing V T q) E)
    (inv : Submodule.map₂ (beta V T) E (LinearMap.ker p ⊓ E) = ⊥)
    (L : CubicPath (induced (tensor V q) E p) D (fun i ω => P (f i ω)) B z)
include pr h g read inv L

theorem FirstData.vertical :
    Match μ D.size 2 ε
      (fun i ω => secondEvaluation E p (pairing V T q) (read₂ V T (x i ω))) B ∧
    Growth μ D.size (3-ε) (fun i ω => z i ω - q (x i ω)) := by
  have a := h.approximation P pr g.toIntrinsicPath
  have l := L.congr (b := fun i ω => onto E p (adjust p P (V.p (x i ω)) (f i ω)))
    (fun i => Eventually.of_forall fun ω => (adjust_covers p P _ _).symm)
  exact ⟨a.evaluation T (onto E p) l read (read.induced p inv) g.toIntrinsicPath
    (lift E p) (onto_lift E p),a.top T (onto E p) l read (read.induced p inv) g⟩

end QINilpotent.PaperI.Detection
