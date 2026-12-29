module

public import QINilpotent.PaperI.PathBounds.Pair

/-! The same saving for each of the two triple terms. -/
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
variable [FiniteDimensional ℝ H] (P : SlowPath V q C D x)
include P

theorem SlowPath.triple_error {y : I → Ω → H} (hy : ∀ i, ∀ᵐ ω ∂μ, y i ω ∈ N)
    (hy₁ : Growth μ D.size (7/10) (fun i ω => slow₁ V C (y i ω)))
    (hy₂ : Growth μ D.size (14/10) (fun i ω => slow₂ V q (y i ω))) :
    Growth μ D.size (28/10) (fun i ω =>
      let a := D.before x i ω
      let b := D.after x i ω
      q ⁅y i ω,⁅a,b⁆⁆ - (tensor V q).T (V.p (y i ω)) (V.p a) (V.p b)) := by
  have l := P.slow.before
  have r := P.slow.after
  have g := ((hy₂.bracket (l.bracket r)).linear q).raise
    (by norm_num : (14/10:ℝ) + (7/10 + 7/10) ≤ 28/10)
  have j := ((hy₁.bracket (l.bracket P.slow_second.after)).linear q).raise
    (by norm_num : (7/10:ℝ) + (7/10 + 14/10) ≤ 28/10)
  have k := ((hy₁.bracket (r.bracket P.slow_second.before)).linear q).raise
    (by norm_num : (7/10:ℝ) + (7/10 + 14/10) ≤ 28/10)
  apply ((g.add j).sub k).congr
  intro i
  filter_upwards [P.at_cut i,hy i] with ω h e
  dsimp only
  rw [P.fast.top_double e h.1 h.2.1,add_sub_cancel_left]
  rfl

end QINilpotent.PaperI.Detection
