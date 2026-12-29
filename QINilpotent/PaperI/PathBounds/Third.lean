module

public import QINilpotent.PaperI.PathBounds.Second

/-! The visible third-layer component has order at most twenty-one tenths. -/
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

theorem SlowPath.slow_third :
    Growth μ D.size (21/10) (fun i ω => slow₃ V T q (x i ω)) := by
  apply D.sew (by norm_num) (P.short.linear _)
  have lh := P.head.before
  have rh := P.head.after
  have l := P.slow.before
  have r := P.slow.after
  have s := P.slow_second.before
  have t := P.slow_second.after
  let d := slow₃ V T q
  have g := ((lh.bracket rh).linear d).raise (by norm_num : (1:ℝ) + 1 ≤ 21/10)
  have j := ((l.bracket t).linear d).raise (by norm_num : (7/10:ℝ) + 14/10 ≤ 21/10)
  have k := ((r.bracket s).linear d).raise (by norm_num : (7/10:ℝ) + 14/10 ≤ 21/10)
  have m := (((l.bracket (l.bracket r)).linear d).sub
    ((r.bracket (l.bracket r)).linear d)).raise (by norm_num :
      (7/10:ℝ) + (7/10 + 7/10) ≤ 21/10)
  apply ((((g.add j).sub k).scale (1/2)).add (m.scale (1/12))).congr
  intro i
  filter_upwards [P.at_cut i] with ω h
  obtain ⟨hl,hr,e⟩ := h
  have eq := e.three hl hr (slow₃ V T q) (fun _ hz => slow₃_kill V T q (P.fast.high hz))
  rw [P.fast.slow₃_bracket T hl hr,P.fast.slow₃_double T hl hl hr,
    P.fast.slow₃_double T hr hl hr] at eq
  exact eq.symm

end QINilpotent.PaperI.Detection
