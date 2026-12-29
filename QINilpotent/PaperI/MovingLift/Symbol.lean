module

public import QINilpotent.PaperI.MovingLift.Definition

/-! The map of graded groups preserves the triple tensor. Its first layer identifies the two common kernels. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)


variable {P Q} (Φ : Identification P Q)

attribute [local instance] gradedMetric graded_left

noncomputable def common (P : Split C) : Submodule ℝ (P.Layer 0) :=
  (graded P).stratified.tensor.common

theorem block_value (x : P.Layer 0) : (Φ.block x).val = Φ.map x.val := by
  change Q.pr 0 (Φ.map x.val) = _
  rw [Φ.first,P.fix_layer]

theorem block_project (x : L) : Φ.block (P.project 0 x) = Q.project 0 (Φ.map x) := by
  apply Subtype.ext
  rw [block_value,P.project_val,Q.project_val,Φ.first]

theorem block_inverse (x : Q.Layer 0) : Φ.block (Φ.symm.block x) = x := by
  apply Subtype.ext
  rw [block_value,block_value]
  exact Φ.map.apply_symm_apply _

theorem graded_bracket (x y : L) :
    Φ.map (P.chart.ad x y) = Q.chart.ad (Φ.map x) (Φ.map y) := by
  have he (z : L) : P.chart.logHom Q.chart Φ.hom Φ.graded_hom.1 z = Φ.map z :=
    Q.chart.exp.injective (P.chart.exp_logHom _ _ _ z)
  rw [← he,ExpChart.logHom_ad P.smooth Q.smooth,he,he]

theorem graded_triple (x y z : P.Layer 0) :
    Φ.map ((graded P).stratified.tensor.T x y z) =
      (graded Q).stratified.tensor.T (Φ.block x) (Φ.block y) (Φ.block z) := by
  rw [(graded P).stratified.tensor_eval,(graded Q).stratified.tensor_eval,graded_bracket,
    graded_bracket]
  simp only [Submodule.subtype_apply,block_value]

theorem block_common (x : P.Layer 0) :
    Φ.block x ∈ common Q ↔ x ∈ common P := by
  constructor
  · intro h y z
    apply Φ.map.injective
    rw [graded_triple,map_zero]
    exact h _ _
  · intro h y z
    rw [← block_inverse Φ y,← block_inverse Φ z,← graded_triple,h,map_zero]

end QINilpotent.PaperI.Moving
