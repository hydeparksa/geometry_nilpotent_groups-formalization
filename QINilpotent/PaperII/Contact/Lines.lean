module

public import QINilpotent.PaperII.Contact.Local
public import QINilpotent.PaperII.Differentiation.Slopes
public import QINilpotent.PaperII.Shared.ContactProof
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Classical derivatives along right multiplication by a one-parameter
subgroup. Locally Lipschitz functions have horizontal derivatives
almost everywhere, both on lines and for Haar measure. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {G L V Y : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}

def along (e : ExpChart G L) (X : L) (f : G → Y) (x : G) (t : ℝ) :=
  f (x * e.exp (t • X))

noncomputable def slope (e : ExpChart G L) (X : L) (f : G → Y) (x : G) :=
  deriv (along e X f x) 0

theorem along_time {f : G → Y} {x : G} {X : L} {v : Y} {t : ℝ}
    (d : HasDerivAt (along e X f x) v t) :
    HasDerivAt (along e X f (x * e.exp (t • X))) v 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at d ⊢
  simpa only [along,zero_add,zero_smul,e.zero,mul_one,mul_assoc,← e.line] using d

variable [IsTopologicalGroup G] {f : G → Y}

omit [NormedSpace ℝ Y] in
theorem continuous_along (X : L) (hf : Continuous f) :
    Continuous (Function.uncurry (along e X f)) :=
  hf.comp (continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const)))

variable [FiniteDimensional ℝ Y] [MeasurableSpace G] [BorelSpace G]

theorem slope_measurable (e : ExpChart G L) (X : L) (hf : Continuous f) :
    StronglyMeasurable (slope e X f) :=
  (stronglyMeasurable_deriv_with_param (continuous_along (e := e) X hf)).comp_measurable
    (measurable_id.prodMk measurable_const)

variable [IsIsometricSMul G G] (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

include H in
theorem slope_ae (v : V) (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂μ, HasDerivAt (along e (i v) f x) (slope e (i v) f x) 0 := by
  let S := {x : G | DifferentiableAt ℝ (along e (i v) f x) 0}
  have ms : MeasurableSet S := (measurableSet_of_differentiableAt_with_param ℝ
    (continuous_along (e := e) (i v) hf.continuous)).preimage
      (measurable_id.prodMk measurable_const)
  suffices hs : ∀ᵐ x ∂μ, x ∈ S from hs.mono fun _ h => DifferentiableAt.hasDerivAt h
  apply ae_of_parallel μ (l := fun t : ℝ => e.exp (t • i v))
    (e.exp.continuous.comp (continuous_id.smul continuous_const)) ms
  intro x
  obtain ⟨_,lip⟩ := path_lip H.horizontal x v
  have eq : along e (i v) f x = f ∘ path H.horizontal x v := by
    funext t
    change f _ = f (x * e.exp (i (t • v)))
    rw [i.map_smul]
  have localLip : LocallyLipschitz (along e (i v) f x) := eq ▸ hf.comp lip.locallyLipschitz
  exact (line_ae localLip).mono fun _ d => (along_time d.hasDerivAt).differentiableAt

end QINilpotent.PaperII.Stratified
