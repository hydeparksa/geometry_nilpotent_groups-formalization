module

public import QINilpotent.PaperII.Polynomial.Frame

/-! A redundant homogeneous frame avoids the need to choose bases of
the individual layers. Each coefficient of a constant field has zero
derivative in the direction it multiplies, by homogeneity. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    (H : Stratified e D i c) {u : L} {m : ℕ}

noncomputable def axisLayer (j : ℕ) (k : Fin (finrank ℝ L)) :=
  H.layer j (finBasis ℝ L k)

noncomputable def coeff (u : L) (j : ℕ) (k : Fin (finrank ℝ L)) (x : L) :=
  axis L k (H.layer j (e.dexp x u))

theorem coeff_smooth (u : L) (j : ℕ) (k : Fin (finrank ℝ L)) :
    ContDiff ℝ ∞ (coeff H u j k) :=
  (axis L k).contDiff.comp ((H.layer j).toContinuousLinearMap.contDiff.comp
    ((ExpChart.smooth_dexp H.smooth).clm_apply contDiff_const))

theorem coeff_scales (hu : u ∈ stratum e i m) (j : ℕ) (k : Fin (finrank ℝ L)) :
    Scales e D (j+1) (m+1) (coeff H u j k) := by
  intro r hr x
  rw [coeff,coeff,← map_smul,← map_smul,← map_smul,← H.weight hu hr,
    dexp_dilate H.smooth hr,H.layer_scale _ hr,map_smul]

theorem coeff_drop (hu : u ∈ stratum e i m) (j : ℕ) (k : Fin (finrank ℝ L)) (x : L) :
    leftDeriv e (axisLayer H j k) (coeff H u j k) x = 0 := by
  have sm := coeff_smooth H u j k
  have h := (coeff_scales H hu j k).left H.smooth sm (j := j) (v := axisLayer H j k)
    (fun _ hr => H.weight (H.layer_mem _ _) hr)
  exact h.zero (smooth_leftDeriv H.smooth sm _).continuous (by omega) x

theorem expand_frame (u x : L) :
    ∑ j ∈ Finset.range c, ∑ k, coeff H u j k x • axisLayer H j k = e.dexp x u := by
  have eq (j : ℕ) :
      ∑ k, coeff H u j k x • axisLayer H j k = H.layer j (e.dexp x u) := by
    unfold coeff axisLayer
    simp only [H.layer_eq (H.layer_mem _ _),← map_smul,← _root_.map_sum,axis_sum]
  simp_rw [eq]
  exact H.sum_layers _

theorem expand_ordinary {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : L → Y} (hp : ContDiff ℝ ∞ p) (u x : L) :
    direction u p x =
      ∑ j ∈ Finset.range c, ∑ k, coeff H u j k x • leftDeriv e (axisLayer H j k) p x := by
  rw [← frame_ordinary H.smooth hp,← expand_frame H u x]
  simp only [leftDeriv,field,_root_.map_sum,map_smul]

end QINilpotent.PaperII.Weak
