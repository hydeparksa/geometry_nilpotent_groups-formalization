module

public import QINilpotent.PaperII.Energy.Cutoff
public import QINilpotent.PaperII.Energy.Matrix
public import QINilpotent.PaperII.Contact.Weak

/-! The product rule for a cut-off times the horizontal displacement.
Only the derivative at Pansu points enters the weak gradient. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {K J : ℝ≥0}
    {M : Subgroup (V ≃ₗ[ℝ] V)} {r s : ℝ}

open Weak

noncomputable def cutDifferential (i : V →ₗ[ℝ] L) (φ : Kernel e) (x : G) : V →L[ℝ] ℝ :=
  (Weak.gradient e φ.val x).comp i.toContinuousLinearMap

noncomputable def localGradient (F : G → G) (φ : Kernel e) (x : G) : V →L[ℝ] V :=
  φ.val x • Energy.gradient H F x + (cutDifferential i φ x).smulRight (H.offset F x)

variable {φ : Kernel e}

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] [FiniteDimensional ℝ L] in
include H in
theorem continuous_cut (φ : Kernel e) : Continuous (cutDifferential i φ) :=
  ((test_smooth φ).gradient H.smooth).continuous.clm_comp continuous_const

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem localGradient_at {x : G} {a : ℝ} (h : φ.val =ᶠ[𝓝 x] fun _ => a) :
    localGradient H F φ x = a • Energy.gradient H F x := by
  ext w
  simp [localGradient,cutDifferential,Forms.gradient_plateau e h,h.eq_of_nhds]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem localGradient_out {x : G} (h : x ∉ tsupport φ.val) :
    localGradient H F φ x = 0 := by
  have eq : φ.val =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp h
  rw [localGradient_at H eq,zero_smul]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ V] in
include H in
theorem test_local (φ : Kernel e) : LocallyLipschitz φ.val := by
  have s : ContDiff ℝ ∞ (φ.val ∘ e.exp) := test_smooth φ
  simpa only [Function.comp_def,e.exp.apply_symm_apply] using!
    (s.of_le (m := 1) (by simp)).locallyLipschitz.comp H.log_local

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ V] in
theorem local_input (hf : LocallyLipschitz F) (φ : Kernel e) :
    LocallyLipschitz (fun x => φ.val x • H.offset F x) := by
  have sm : ContDiff ℝ 1 (fun z : ℝ × V => z.1 • z.2) := by fun_prop
  exact sm.locallyLipschitz.comp ((test_local H φ).prodMk (H.offset_local hf))

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem local_deriv {x : G} (hx : pansuAt D F x) (φ : Kernel e) (w : V) :
    HasDerivAt (Stratified.along e (i w) (fun y => φ.val y • H.offset F y) x)
      (localGradient H F φ x w) 0 := by
  have hh : pansuAt D F (x * e.exp ((0 : ℝ) • i w)) := by simpa [e.zero]
  have z := (field_zero H.smooth (test_smooth φ) x (i w)).smul (offset_deriv H w hh)
  simpa only [localGradient,Energy.gradient,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,cutDifferential,
    field,Stratified.along,LinearMap.sub_apply,LinearMap.id_apply,zero_smul,e.zero,
    mul_one,add_comm] using! z

end QINilpotent.PaperII.Energy
