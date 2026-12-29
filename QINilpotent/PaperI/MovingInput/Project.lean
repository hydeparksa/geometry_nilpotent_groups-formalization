module

public import QINilpotent.PaperI.MovingInput.Scale
public import QINilpotent.PaperI.WordBisection.Bound
public import QINilpotent.PaperI.WordFirst.Abelian

/-! A graded projection of the free lift covers the required first coordinate, with linear extent along every segment. -/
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
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)
attribute [local instance] gradedMetric graded_left
variable {β : V →ₗ[ℝ] Q.Layer 0} {γ : X →* Q.Point}
    (hg : Flow.Graded Q.chart (Q.Layer 0).subtype a i γ β)

noncomputable def liftLog (γ : X →* Q.Point) (f : X → V) (w : List V) :=
  Q.chart.exp.symm (γ (travel S f w))

include hg

theorem travel_first_block {K : ℝ≥0} {f : X → V} (hf : LipschitzWith K f) (w : List V) :
    Q.project 0 (liftLog Q S γ f w) = β (f (wordPoint S w) - f 1) := by
  rw [← graded_first, liftLog]
  change (graded Q).stratified.horizontal.p (Q.chart.exp _) = _
  rw [Q.chart.exp.apply_symm_apply,hg.horizontal (graded Q).stratified S,travel_first S hf]

theorem travel_extent (K : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : X → V}, LipschitzWith K f → ∀ w,
      gauge Q (liftLog Q S γ f w) ≤ B * (wordCost w + 1) := by
  obtain ⟨C,hC⟩ := lift_bound S.horizontal
  obtain ⟨J,hJ⟩ := graded_lip S (graded Q).stratified hg
  refine ⟨J * (C * (K * (C:ℝ))),by positivity,?_⟩
  intro f hf w
  rw [gauge_dist,liftLog,Q.chart.exp.apply_symm_apply,mul_assoc]
  have est := hJ.dist_le_mul 1 (travel S f w)
  rw [map_one] at est
  refine est.trans (mul_le_mul_of_nonneg_left ((travel_bound S hC hf w).trans ?_) J.coe_nonneg)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)

omit hg [IsIsometricSMul X X] [FiniteDimensional ℝ V] in
theorem travel_cut {K : ℝ≥0} {f : X → V} (hf : LipschitzWith K f)
    {w u v : List V} (div : Division S w u v) :
    liftLog Q S γ f w = Q.prod 0 (liftLog Q S γ f u)
      (liftLog Q S γ (fun z => f (wordPoint S u * z)) v) := by
  apply Q.chart.exp.injective
  simp only [liftLog,← Q.chart_mul,Q.chart.exp.apply_symm_apply,div.lifted hf,map_mul]

end QINilpotent.PaperI.Moving
