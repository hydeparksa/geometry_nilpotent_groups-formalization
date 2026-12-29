module

public import QINilpotent.PaperI.PathStable.Vertical

/-! The four estimates of le:path under the local and first-layer hypotheses. -/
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

theorem Growth.prod {Ω I A F : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup F] [Module ℝ F]
    {r : I → ℝ} {a : ℝ} {u : I → Ω → A} {v : I → Ω → F}
    (hu : Growth μ r a u) (hv : Growth μ r a v) :
    Growth μ r a (fun i ω => (u i ω,v i ω)) := by
  apply ((hu.linear (LinearMap.inl ℝ A F)).add (hv.linear (LinearMap.inr ℝ A F))).congr
  exact fun _ => Eventually.of_forall fun _ => by simp

include pr h g read inv L

theorem FirstData.compare (comp : ∀ u v, π₂ (beta V T u v) = γ (p u) (p v))
    (l : PairPath γ D (fun i ω => (P (f i ω)).val) y) :
    Growth μ D.size (1-ε) (fun i ω => f i ω - (P (f i ω)).val) ∧
    Growth μ D.size (1-ε) (fun i ω => P (f i ω) - P (p (V.p (x i ω)))) ∧
    Growth μ D.size (2-ε) (fun i ω =>
      (y i ω,B i ω) - projectPair E p (pairing V T q) π₂ (read₂ V T (x i ω))) ∧
    Growth μ D.size (3-ε) (fun i ω => z i ω - q (x i ω)) := by
  obtain ⟨hb,hz⟩ := h.vertical T P pr g read inv L
  have hy := h.ordinary T P pr g.toIntrinsicPath comp l
  exact ⟨h.off P pr,h.projected P,hy.symm.diff.prod hb.symm.diff,hz⟩

end QINilpotent.PaperI.Detection
