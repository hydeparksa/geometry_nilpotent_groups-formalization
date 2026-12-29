module

public import QINilpotent.PaperI.PathBounds.Third

/-! After the leading pairing is removed all remaining terms have order strictly below three. -/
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

theorem SlowPath.pair_error :
    Growth μ D.size (28/10) (fun i ω =>
      let a := D.before x i ω
      let b := D.after x i ω
      q ⁅a,b⁆ - (pairing V T q (V.p a) (read₂ V T b) - pairing V T q (V.p b) (read₂ V T a))) := by
  have g := ((P.head.before.bracket P.head.after).linear q).raise
    (by norm_num : (1:ℝ) + 1 ≤ 28/10)
  have j := ((P.slow_second.before.bracket P.slow_second.after).linear q).raise
    (by norm_num : (14/10:ℝ) + 14/10 ≤ 28/10)
  have k := ((P.slow.before.bracket (P.slow_third T).after).linear q).raise
    (by norm_num : (7/10:ℝ) + 21/10 ≤ 28/10)
  have l := ((P.slow.after.bracket (P.slow_third T).before).linear q).raise
    (by norm_num : (7/10:ℝ) + 21/10 ≤ 28/10)
  apply (((g.add j).add k).sub l).congr
  intro i
  filter_upwards [P.at_cut i] with ω h
  dsimp only
  rw [P.fast.top_bracket T h.1 h.2.1,add_sub_cancel_left]
  rfl

theorem SlowPath.fourth_error :
    Growth μ D.size (28/10) (fun i ω =>
      let a := D.before x i ω
      let b := D.after x i ω
      q ⁅b,⁅a,⁅a,b⁆⁆⁆) := by
  have l := P.slow.before
  have r := P.slow.after
  have g := (r.bracket (l.bracket (l.bracket r))).linear q
  apply (g.raise (by norm_num : (7/10:ℝ) + (7/10 + (7/10 + 7/10)) ≤ 28/10)).congr
  intro i
  filter_upwards [P.at_cut i] with ω h
  exact (P.fast.top_four h.2.1 h.1 h.1 h.2.1).symm

end QINilpotent.PaperI.Detection
