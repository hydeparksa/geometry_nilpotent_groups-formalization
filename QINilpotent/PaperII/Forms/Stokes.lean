module

public import QINilpotent.PaperII.Forms.Wedge
public import QINilpotent.PaperII.Weak.Integration
public import QINilpotent.PaperII.Volume.Haar

/-! Stokes' formula on a cycle. The integral of each left derivative
vanishes by right invariance of Haar measure. All bracket terms are
annihilated by the cycle. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] in
theorem gradient_support {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : ExpChart G L)
    (u : G → Y) : tsupport (gradient e u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  refine Function.support_subset_iff'.mpr fun x hx => ?_
  have t : Tendsto (fun z => x * e.exp z) (𝓝 0) (𝓝 x) := by
    simpa only [e.zero,mul_one] using
      (show Continuous (fun z => x * e.exp z) from continuous_const.mul e.exp.continuous).tendsto 0
  have eq : (fun z => u (x * e.exp z)) =ᶠ[𝓝 0] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).comp_tendsto t
  rw [gradient,eq.fderiv_eq,fderiv_const_apply]

include H in
theorem integral_field_zero {u : G → ℝ} (hu : smooth e u) (hc : HasCompactSupport u) (v : L) :
    (∫ x, field e v u x ∂μ) = 0 := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  let φ : Test e univ := ⟨u,hu,hc,subset_univ _⟩
  let f : C(G, ℝ) := ⟨fun _ => 1,continuous_const⟩
  have eq (s : ℝ) : (∫ y, (Weak.shift H.smooth v s φ).val y • f y ∂μ) = ∫ y, u y ∂μ := by
    simpa only [f,smul_eq_mul,ContinuousMap.coe_mk,mul_one] using!
      shift_change H.smooth μ v s φ f
  have d := moving_vector μ H.smooth f v φ 0
  simp only [eq] at d
  rw [Weak.shift_zero H.smooth] at d
  have diff := d.unique (hasDerivAt_const _ _)
  simpa only [f,ContinuousMap.coe_mk,smul_eq_mul,mul_one,integral_neg,neg_eq_zero] using! diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : G → E}
omit [FiniteDimensional ℝ L] in
include H in
theorem gradient_int (hu : smooth e u) (hc : HasCompactSupport u) :
    Integrable (gradient e u) μ :=
  (hu.gradient H.smooth).continuous.integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) (gradient_support e u))

include H in
theorem integral_gradient_zero [FiniteDimensional ℝ E] (hu : smooth e u) (hc : HasCompactSupport u) :
    (∫ x, gradient e u x ∂μ) = 0 := by
  have h := gradient_int H μ hu hc
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.integral_apply h]
  apply (Module.evalEquiv ℝ E).injective
  apply LinearMap.ext
  intro a
  let A := a.toContinuousLinearMap
  have hi : Integrable (fun x => gradient e u x v) μ :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp h
  have hs : smooth e (A ∘ u) := A.contDiff.comp (show ContDiff ℝ ∞ (u ∘ e.exp) from hu)
  have eq (x : G) : A (gradient e u x v) = field e v (A ∘ u) x := by
    have d := A.hasFDerivAt.comp_hasDerivAt 0 (field_zero H.smooth hu x v)
    exact d.unique (field_zero H.smooth hs x v)
  change A (∫ x, gradient e u x v ∂μ) = A 0
  rw [← A.integral_comp_comm hi,map_zero]
  simp_rw [eq]
  exact integral_field_zero H μ hs (hc.comp_left (map_zero A)) v

include H in
theorem stokes {u : G → Form L n} {C : Chain L (n+1)} (hC : Cycle e C) (hu : smooth e u) (hc : HasCompactSupport u) :
    (∫ x, C (exterior e u x) ∂μ) = 0 := by
  let A := C.comp (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ L ℝ (n := n))
  have eq (x : G) : C (exterior e u x) = A (gradient e u x) := by
    rw [split H hu,map_add,hC,add_zero]
    rfl
  simp_rw [eq]
  rw [A.integral_comp_comm (gradient_int H μ hu hc),integral_gradient_zero H μ hu hc,map_zero]

end QINilpotent.PaperII.Forms
