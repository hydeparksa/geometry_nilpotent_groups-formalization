module

public import QINilpotent.PaperI.EstimateEnergy.Window
public import QINilpotent.PaperI.EstimateEnergy.Residual
public import QINilpotent.PaperI.EstimateEnergy.Local

/-! Smoothing the equations. The time row and each auxiliary square
commute with left convolution on distributions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap
open Operator

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    {ι : Type*} (X : ι → L) (φ : Kernel e) (W : 𝓢(L,ℝ) →L[ℝ] ℝ)

noncomputable def regularise (g : G) : ℝ :=
  leftSmooth C (asSchwartz φ) W (e.exp.symm g)

theorem regularise_smooth : smooth e (regularise C φ W) :=
  chart_smooth e (leftSmooth_contDiff C φ W)

theorem regularise_field (v : L) :
    field e v (regularise C φ W) = regularise C φ (-(W.comp (leftS C v))) := by
  funext g
  have h := congrFun (smooth_derivative C φ W v) (e.exp.symm g)
  rw [leftDeriv,e.exp.apply_symm_apply] at h
  exact h

theorem regularise_square (j : ι) :
    field e (X j) (field e (X j) (regularise C φ W)) =
      regularise C φ (W.comp (onS C X (adj ((FreeAlgebra.ι ℝ j)^2)))) := by
  rw [regularise_field,regularise_field,adj_pow,adj_letter,neg_sq,map_pow,onS_letter,sq]
  congr 1
  ext f
  exact neg_neg _

theorem regularise_heat (T : Letters ι) {y : ι} (hy : T.clock = some y) :
    heatRow e (X y) T.space X (regularise C φ W) =
      regularise C φ (W.comp (onS C X (adj T.heat))) := by
  funext g
  simp only [heatRow,regularise_square C X]
  rw [regularise_field]
  simp only [Letters.heat,hy,Letters.temporalOp,
    Letters.laplace,map_add,_root_.map_sum,adj_letter,map_neg,onS_letter,regularise,leftSmooth,
    ContinuousLinearMap.comp_apply,add_apply,_root_.neg_apply,
    sum_apply]

end QINilpotent.PaperI.Estimates.Heat.Energy
