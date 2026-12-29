module

public import QINilpotent.PaperI.PathBounds.Log

/-! The part of the second layer which can occur in a fourth bracket costs at most seven fifths. -/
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

structure SlowPath (V : Piece N (second N) U) (q : H →ₗ[ℝ] Z) (C : Submodule ℝ U)
    (D : Bisection μ I) (x : I → Ω → H) : Prop extends IntrinsicPath V D x where
  fast : Fast V q C
  slow : Growth μ D.size (7/10) (fun i ω => slow₁ V C (x i ω))

variable [FiniteDimensional ℝ H] (P : SlowPath V q C D x)
include P

theorem SlowPath.slow_second :
    Growth μ D.size (14/10) (fun i ω => slow₂ V q (x i ω)) := by
  apply D.sew (by norm_num) (P.short.linear _)
  have w := ((P.slow.before.bracket P.slow.after).linear (slow₂ V q)).scale (1/2)
  apply (w.raise (by norm_num : (7/10:ℝ) + 7/10 ≤ 14/10)).congr
  intro i
  filter_upwards [P.at_cut i] with ω h
  obtain ⟨hl,hr,e⟩ := h
  exact ((e.two hl hr (slow₂ V q) (fun _ hz => slow₂_kill V q (P.fast.above hz))).trans
    (congrArg ((1/2 : ℝ) • ·) (P.fast.slow₂_bracket hl hr))).symm

end QINilpotent.PaperI.Detection
