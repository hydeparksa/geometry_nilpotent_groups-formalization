module

public import QINilpotent.PaperI.MovingTests.Sets
public import QINilpotent.PaperI.FreeModel.Graded
public import QINilpotent.PaperI.DetectScales.LeastChord

/-! For ordinary readings the auxiliary extension detects exactly the ambient triple. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)

attribute [local instance] gradedMetric graded_left
  Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {U : Submodule ℝ (Q.Layer 0)} {n : ℕ} (W : Free.Model U n) (le : m ≤ n)

noncomputable def extension : Geometry.Extension W.H ((graded Q).stratified.leaf U) M where
  π := W.hom ((graded Q).stratified.leaf U).central le
    (Stratified.leafIncl Q.chart (Q.Layer 0).subtype U)
  graded := W.projection _ le
  third := (W.linear (graded Q).stratified.central le
    ((Q.Layer 0).subtype.comp U.subtype)).toLinearMap
  ordinary x _ hz := by
    let T := (graded Q).stratified
    let π := W.hom (T.leaf U).central le (Stratified.leafIncl Q.chart (Q.Layer 0).subtype U)
    have h : (T.horizontal.H U).subtype.comp π =
        W.hom T.central le ((Q.Layer 0).subtype.comp U.subtype) := by
      apply W.ext
      intro v
      rw [MonoidHom.comp_apply,show π _ = _ from W.hom_lift _ _ _ _,W.hom_lift]
      rfl
    apply Subtype.ext
    change ((T.horizontal.H U).subtype.comp π) (W.e.exp x) = 1
    rw [h,← W.exp_linear]
    exact (congrArg Q.chart.exp hz).trans Q.chart.zero

theorem read_ordinary (u v w : U) :
    (extension Q W le).read ((extension Q W le).stratified.tensor.T u v w) =
      (graded Q).stratified.tensor.T u.val v.val w.val := by
  rw [Geometry.Extension.read_tensor,W.H.tensor_eval,(graded Q).stratified.tensor_eval]
  exact W.linear_triple _ _ _ u v w

theorem detects_ordinary (u v w : U) :
    (extension Q W le).stratified.tensor.T u v w = 0 ↔
      (graded Q).stratified.tensor.T u.val v.val w.val = 0 := by
  rw [← read_ordinary Q W le]
  refine ⟨fun h => by rw [h,map_zero],fun h => (extension Q W le).faithful ?_ h⟩
  rw [Stratified.tensor_eval]
  exact mem_next_stratum u (mem_next_stratum v (mem_first_stratum _ _ w))

end QINilpotent.PaperI.Moving
