module

public import QINilpotent.PaperI.AreaProducts.Algebra

/-! Continuity of parameterised fields in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Hilbert μ} {x : Hilbert μ}

def Regular (f : X → Hilbert μ) := ∀ t, Approaches μ (𝓝 t) (fun s => ⇑(f s)) ⇑(f t)

namespace Regular

theorem all (h : Regular f) (t : X) : All (f t) := (h t).target

theorem continuous (h : Regular f) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply ((h t).dist (p := 2) (by norm_num) (by simp)).congr'
  exact Eventually.of_forall fun s =>
    ((size_two _).symm.trans (lp_ae _ (Lp.coeFn_sub _ _))).symm

theorem fourth_cont (h : Regular f) : Continuous (fun t => fourth (f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hh : Approaches μ (𝓝 t) (fun v => ⇑(fourth (f v))) ⇑(fourth (f t)) :=
    (h t).congr (Eventually.of_forall fun s => (fourth_ae (h.all s)).symm)
      (fourth_ae (h.all t)).symm
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  apply (hh.dist (p := 4) (by norm_num) (by norm_num)).congr'
  exact Eventually.of_forall fun s =>
    ((Lp.norm_def (fourth (f s) - fourth (f t))).trans (lp_ae _ (Lp.coeFn_sub _ _))).symm

theorem comp (h : Regular f) {u : Y → X} (hu : Continuous u) :
    Regular (fun t => f (u t)) :=
  fun _ => (h _).comp (hu.tendsto _)

theorem shift [IsProbabilityMeasure μ] (h : Regular f) (U : Flow μ) (r : ℝ) :
    Regular (fun t => U.T r (f t)) := by
  intro t
  exact ((h t).shift (U.P.mp (Multiplicative.ofAdd r))).congr
    (Eventually.of_forall fun s => (U.P.apply _ (f s)).symm) (U.P.apply _ (f t)).symm

variable [IsProbabilityMeasure μ]

theorem fixed (hx : All x) : Regular (fun _ : X => x) :=
  fun _ => Approaches.fixed hx

theorem add (h : Regular f) (j : Regular g) : Regular (fun t => f t + g t) := by
  intro t
  exact ((h t).add (j t)).congr (Eventually.of_forall fun _ => (Lp.coeFn_add _ _).symm)
    (Lp.coeFn_add _ _).symm

theorem product (h : Regular f) (j : Regular g) : Regular (fun t => product (f t) (g t)) := by
  intro t
  exact ((h t).smul (j t)).congr
    (Eventually.of_forall fun s => (product_ae (h.all s) (j.all s)).symm)
    (product_ae (h.all t) (j.all t)).symm

end Regular

end QINilpotent.PaperI.Areas
