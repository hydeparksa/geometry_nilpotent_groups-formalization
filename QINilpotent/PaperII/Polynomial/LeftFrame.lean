module

public import QINilpotent.PaperII.Polynomial.Horizontal

/-! Conversely, every left invariant field is an ordinary divergence.
The same weight calculation now applies to the coefficients of the
left invariant field in a constant frame. -/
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

noncomputable def axisCoord (j : ℕ) (k : Fin (finrank ℝ L)) :=
  (axis L k).comp (H.layer j).toContinuousLinearMap

theorem coord_scales (j : ℕ) (k : Fin (finrank ℝ L)) :
    Scales e D (j+1) 0 (axisCoord H j k) := by
  intro r hr x
  change r^0 • axis L k (H.layer j (D.linear e r x)) = _ • axis L k (H.layer j x)
  rw [pow_zero,one_smul,H.layer_scale _ hr,map_smul]

theorem coord_sum (x : L) :
    ∑ j ∈ Finset.range c, ∑ k, axisCoord H j k x • axisLayer H j k = x := by
  have eq (j : ℕ) : ∑ k, axisCoord H j k x • axisLayer H j k = H.layer j x := by
    change ∑ k, axis L k (H.layer j x) • H.layer j (finBasis ℝ L k) = _
    simp only [← map_smul,← _root_.map_sum,axis_sum,H.layer_eq (H.layer_mem _ _)]
  simp_rw [eq]
  exact H.sum_layers x

noncomputable def leftCoeff (u : L) (j : ℕ) (k : Fin (finrank ℝ L)) :=
  leftDeriv e u (axisCoord H j k)

theorem leftCoeff_smooth (u : L) (j : ℕ) (k : Fin (finrank ℝ L)) :
    ContDiff ℝ ∞ (leftCoeff H u j k) :=
  smooth_leftDeriv H.smooth (axisCoord H j k).contDiff u

theorem leftCoeff_drop (hu : u ∈ stratum e i m) (j : ℕ) (k : Fin (finrank ℝ L)) (x : L) :
    direction (axisLayer H j k) (leftCoeff H u j k) x = 0 := by
  have h := (coord_scales H j k).left H.smooth (axisCoord H j k).contDiff
    (j := m) (v := u) (fun _ hr => H.weight hu hr)
  have d := h.deriv (leftCoeff_smooth H u j k) (j := j) (v := axisLayer H j k)
    (fun _ hr => H.weight (H.layer_mem _ _) hr)
  exact d.zero (smooth_direction (leftCoeff_smooth H u j k) _).continuous (by omega) x

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem left_chain {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (law : smoothLaw e) {p : L → Y} (hp : ContDiff ℝ ∞ p) (u x : L) :
    leftDeriv e u p x = fderiv ℝ p x (leftDeriv e u id x) := by
  have d := (hp.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    (left_at law contDiff_id u x)
  rw [id_eq,show e.product (x,(0 : ℝ) • u) = x by simp [ExpChart.product,e.zero]] at d
  exact (left_at law hp u x).unique d

theorem expand_left {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : L → Y} (hp : ContDiff ℝ ∞ p) (u x : L) :
    leftDeriv e u p x =
      ∑ j ∈ Finset.range c, ∑ k, leftCoeff H u j k x • direction (axisLayer H j k) p x := by
  have eq (j k) : leftCoeff H u j k x = axisCoord H j k (leftDeriv e u id x) := by
    rw [leftCoeff,left_chain H.smooth (axisCoord H j k).contDiff,ContinuousLinearMap.fderiv]
  rw [left_chain H.smooth hp,← coord_sum H (leftDeriv e u id x)]
  simp only [eq,_root_.map_sum,map_smul,direction]

variable {Ω : Set G}

theorem left_test_frame (hu : u ∈ stratum e i m) (φ : Test e Ω) :
    testField (stratifiedLaw H) Ω u φ =
      ∑ j ∈ Finset.range c, ∑ k, ordinary (axisLayer H j k)
        (timesTest (leftCoeff_smooth H u j k) φ) := by
  apply value_ext
  intro x
  rw [← left_value,expand_left H (value_smooth φ),value_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [value_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [ordinary_times]
  change _ = value _ x + value _ x
  rw [timesTest_value,timesTest_value,ordinary_value,leftCoeff_drop H hu,zero_mul,zero_add]
  rfl

theorem weak_left_frame (hu : u ∈ stratum e i m) (F : Functional e Ω) :
    weakField (stratifiedLaw H) Ω u F =
      ∑ j ∈ Finset.range c, ∑ k, times (leftCoeff_smooth H u j k)
        (weakOrd e Ω (axisLayer H j k) F) := by
  apply LinearMap.ext
  intro φ
  rw [weakField_apply,left_test_frame H hu]
  simp only [LinearMap.sum_apply,times_apply,weakOrd_apply,_root_.map_sum,
    Finset.sum_neg_distrib]

variable [MeasurableSpace L] [BorelSpace L] {ν : Measure L} [IsAddHaarMeasure ν]
    {F : Functional e Ω} {p : L → ℂ}

theorem Represents.left (h : Represents ν F p) (hu : u ∈ stratum e i m) :
    Represents ν (weakField (stratifiedLaw H) Ω u F) (leftDeriv e u p) := by
  rw [weak_left_frame H hu,funext (expand_left H h.1 u)]
  exact Represents.sum _ fun _ _ => Represents.sum _ fun j _ =>
    (h.partial _).times (leftCoeff_smooth H u _ j)

end QINilpotent.PaperII.Weak
