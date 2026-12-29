module

public import QINilpotent.PaperII.Admissible.Rules

/-! Horizontal derivatives agree almost everywhere on the coincidence
set. On each horizontal line a point at which the derivatives differ
must be isolated among the points of agreement. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : G → E}

variable [FiniteDimensional ℝ E]

theorem line_agree {a b : ℝ → E} (ha : LocallyLipschitz a) (hb : LocallyLipschitz b) :
    ∀ᵐ t : ℝ, a t = b t → ∃ d, HasDerivAt a d t ∧ HasDerivAt b d t := by
  let S := {t | a t = b t}
  have good : ∀ᵐ t : ℝ, t ∉ {x ∈ S | 𝓝[S ∩ Ioi x] x = ⊥} :=
    ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using
      (countable_setOfPred_isolated_right_within (s := S)).measure_zero volume)
  filter_upwards [good,line_ae ha,line_ae hb] with t g d e
  intro eq
  have n : (𝓝[S ∩ Ioi t] t).NeBot := ⟨fun z => g ⟨eq,z⟩⟩
  have u : UniqueDiffWithinAt ℝ S t := by
    rw [uniqueDiffWithinAt_iff_accPt,accPt_principal_iff_nhdsWithin]
    exact n.mono (nhdsWithin_mono _ fun x hx => ⟨hx.1,(show t < x from hx.2).ne'⟩)
  have l : HasDerivWithinAt a (deriv b t) S t :=
    e.hasDerivAt.hasDerivWithinAt.congr (fun _ m => m) eq
  refine ⟨_,d.hasDerivAt,?_⟩
  rw [← d.hasDerivAt.hasDerivWithinAt.derivWithin u,l.derivWithin u]
  exact e.hasDerivAt

omit [FiniteDimensional ℝ V] in
theorem slope_agree (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hu : LocallyLipschitz u) (hw : LocallyLipschitz w) (v : V) :
    ∀ᵐ x ∂μ, u x = w x → Stratified.slope e (i v) u x = Stratified.slope e (i v) w x := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let S := {x | u x = w x → Stratified.slope e (i v) u x = Stratified.slope e (i v) w x}
  have ms : MeasurableSet S := by
    simp only [S,imp_iff_not_or,ofPred_or]
    exact (isClosed_eq hu.continuous hw.continuous).measurableSet.compl.union
      (measurableSet_eq_fun (slope_measurable e (i v) hu.continuous).measurable
        (slope_measurable e (i v) hw.continuous).measurable)
  apply ae_of_parallel μ (l := fun t : ℝ => e.exp (t • i v))
    (e.exp.continuous.comp (continuous_id.smul continuous_const)) ms
  intro x
  obtain ⟨_,lip⟩ := path_lip H.horizontal x v
  have l (g : G → E) (h : LocallyLipschitz g) :
      LocallyLipschitz (Stratified.along e (i v) g x) := by
    have eq : Stratified.along e (i v) g x = g ∘ path H.horizontal x v := by
      funext t
      change g _ = g (x * e.exp (i (t • v)))
      rw [i.map_smul]
    exact eq ▸ h.comp lip.locallyLipschitz
  filter_upwards [line_agree (l _ hu) (l _ hw)] with t h
  intro eq
  obtain ⟨d,a,b⟩ := h eq
  exact (along_time a).deriv.trans (along_time b).deriv.symm

theorem diff_agree (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (hu : LocallyLipschitz u) (hw : LocallyLipschitz w) :
    ∀ᵐ x ∂μ, u x = w x → diff e i u x = diff e i w x := by
  filter_upwards [ae_all_iff.mpr fun j => slope_agree H μ hu hw (finBasis ℝ V j)] with x k
  intro eq
  apply (finBasis ℝ V).ext
  intro j
  rw [diff_basis,diff_basis,k j eq]

end QINilpotent.PaperII.Admissible
