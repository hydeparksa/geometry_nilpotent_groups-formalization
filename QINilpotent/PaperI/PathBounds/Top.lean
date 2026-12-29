module

public import QINilpotent.PaperI.PathBounds.Triple

/-! The cubic law controls the selected component, with a uniform saving of one fifth. -/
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

noncomputable def cubicTerm (t : Triple U Z) (m : U →ₗ[ℝ] W →ₗ[ℝ] Z) (a b : U) (s u : W) :=
  (1/2 : ℝ) • (m a u - m b s) + (1/12 : ℝ) • (t.T a a b - t.T b a b)

theorem SlowPath.cubic_error :
    Growth μ D.size (28/10) (fun i ω =>
      let a := D.before x i ω
      let b := D.after x i ω
      D.defect (fun j t => q (x j t)) i ω -
        cubicTerm (tensor V q) (pairing V T q) (V.p a) (V.p b) (read₂ V T a) (read₂ V T b)) := by
  have l := P.triple_error (y := D.before x) (fun i => (P.at_cut i).mono fun _ e => e.1)
    P.slow.before P.slow_second.before
  have r := P.triple_error (y := D.after x) (fun i => (P.at_cut i).mono fun _ e => e.2.1)
    P.slow.after P.slow_second.after
  apply ((((P.pair_error T).scale (1/2)).add ((l.sub r).scale (1/12))).sub
    (P.fourth_error.scale (1/24))).congr
  intro i
  filter_upwards [P.law i] with ω h
  have e : D.defect (fun j t => q (x j t)) i ω = _ := h.four q P.fast.stop
  dsimp only [cubicTerm]
  rw [e]
  simp only [smul_sub]
  abel

end QINilpotent.PaperI.Detection
