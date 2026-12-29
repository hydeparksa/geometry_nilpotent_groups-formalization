module

public import QINilpotent.PaperI.DetectMark.Lift
public import QINilpotent.PaperI.DetectMark.Identify
public import QINilpotent.PaperI.FreePassing.Chord

/-! The ordinary cubic evaluation factors through the third intrinsic piece. For detection at the next level the ordinary evaluation will be zero. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric
open Cuts PaperII.Weak

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    (Q : Split D)
    {U Z : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
attribute [local instance] gradedMetric graded_left

theorem graded_cube (a b c : M) :
    (graded Q).stratified.tensor.T (Q.project 0 a) (Q.project 0 b) (Q.project 0 c) =
      Q.pr 2 (d.ad a (d.ad b c)) := by
  change Q.chart.ad (Q.pr 0 a) (Q.chart.ad (Q.pr 0 b) (Q.pr 0 c)) = _
  rw [Q.ad_symbol (i := 0) (j := 0) (x := b) (y := c) Submodule.mem_top Submodule.mem_top]
  exact Q.ad_symbol (i := 0) (j := 1) Submodule.mem_top
    ((intrinsic D).lower b (p := 0) Submodule.mem_top)

theorem ordinary_cube :
    let _ := ExpChart.lieRing D.smooth
    let _ := ExpChart.lieAlgebra D.smooth
    ∀ (I : LieIdeal ℝ M) (V : Piece I (second I) U) (E : Submodule ℝ U)
      (q : Piece (third I) (fourth I) Z),
      let p := (Q.project 0).comp V.s
      ∀ x y z : Image E p, ((Q.pr 2).comp q.s) ((induced (tensor V q.p) E p).T x y z) =
        (graded Q).stratified.tensor.T x.val y.val z.val := by
  let _ := ExpChart.lieRing D.smooth
  let _ := ExpChart.lieAlgebra D.smooth
  intro _ _ I V E q p x y z
  have third_le : third I ≤ layer M 2 := by
    change ⁅I,second I⁆ ≤ layer M (1+1)
    rw [layer,LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.mono_lie le_top (second_derived I)
  have kill : ∀ a ∈ fourth I, Q.pr 2 a = 0 :=
    kill_bracket (Q.pr 2) I (third I) (fun a _ b hb =>
      Q.kill (by decide : 2 < 3) ((intrinsic D).lower a (p := 2) (third_le hb)))
  let s := V.s.comp (E.subtype.comp (Detection.lift E p))
  have eq (u : Image E p) : Q.project 0 (s u) = u.val :=
    congrArg Subtype.val (onto_lift E p u)
  have mem (u) : s u ∈ I := V.mem _
  change Q.pr 2 (q.s (q.p ⁅s x,⁅s y,s z⁆⁆)) = _
  rw [q.descend _ kill _ (LieSubmodule.lie_mem_lie (mem _)
    (LieSubmodule.lie_mem_lie (mem _) (mem _))),← eq x,← eq y,← eq z]
  exact (graded_cube D Q _ _ _).symm

end QINilpotent.PaperI.Geometry
