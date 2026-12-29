module

public import QINilpotent.PaperI.PathComparison.Action

/-! A changed first input and a changed action in a leading mixed term. -/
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

theorem matched_pair [FiniteDimensional ℝ U] {v : I → Ω → U} {w : I → Ω → W}
    (ρ : E →ₗ[ℝ] J) (m : U →ₗ[ℝ] W →ₗ[ℝ] Z)
    (l : Growth μ D.size 1 s) (h : Growth μ D.size (1-ε) (fun i ω => v i ω - (s i ω).val))
    (k : Growth μ D.size 2 w)
    (j : Match μ D.size 2 ε (fun i ω => actOn E m (w i ω))
      (fun i ω => restrictAct Z ρ (B i ω))) :
    Growth μ D.size (3-ε) (fun i ω => m (v i ω) (w i ω) - B i ω (ρ (s i ω))) := by
  have g := (h.bilinear k m).raise (by linarith : 1-ε+2 ≤ 3-ε)
  have f := (j.diff.apply l).raise (by linarith : 2-ε+1 ≤ 3-ε)
  apply (g.add f).congr
  intro i
  filter_upwards with ω
  simp only [map_sub,LinearMap.sub_apply]
  change m (v i ω) (w i ω) - m (s i ω).val (w i ω) +
    (m (s i ω).val (w i ω) - B i ω (ρ (s i ω))) = _
  abel

theorem matched_triple [FiniteDimensional ℝ U]
    {v₁ v₂ v₃ : I → Ω → U} {s₁ s₂ s₃ : I → Ω → E}
    (ρ : E →ₗ[ℝ] J) (t₀ : Triple U Z) (t : Triple J Z)
    (desc : ∀ u v w : E, t.T (ρ u) (ρ v) (ρ w) = t₀.T u v w)
    (h : Match μ D.size 1 ε v₁ (fun i ω => (s₁ i ω).val))
    (k : Match μ D.size 1 ε v₂ (fun i ω => (s₂ i ω).val))
    (l : Match μ D.size 1 ε v₃ (fun i ω => (s₃ i ω).val)) :
    Growth μ D.size (3-ε) (fun i ω => t₀.T (v₁ i ω) (v₂ i ω) (v₃ i ω) -
      t.T (ρ (s₁ i ω)) (ρ (s₂ i ω)) (ρ (s₃ i ω))) := by
  simp only [desc]
  exact (h.triple k l t₀).diff

end QINilpotent.PaperI.Detection
