module

public import QINilpotent.PaperII.Area.Patch

/-! Push a real weight through one patch by extending the inverse
branch off its image by zero. The Borel extension used in the proof
does not affect the value on the image. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

variable {G : Type*} [MetricSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {F : G → G} {r b : G → ℝ} {K A U W : Set G} {y x : G} {M : ℝ}
variable [Nonempty G] (q : Patch μ F r K)

include q in
omit [BorelSpace G] [Nonempty G] in
theorem Patch.inj : InjOn F K :=
  fun _ m _ b e => unique (q.fits _ b) (q.fits _ m).source e

omit [BorelSpace G] [Nonempty G] in
theorem Patch.entire : F ⁻¹' (F '' K) ∩ q.U = K := by
  ext x
  constructor
  · rintro ⟨⟨y,m,e⟩,b⟩
    exact (unique (q.fits y m) b e.symm).symm ▸ m
  exact fun h => ⟨mem_image_of_mem F h,(q.fits x h).source⟩

noncomputable def Patch.weight (b : G → ℝ) :=
  (F '' K).indicator (fun y => q.a * b (Function.invFunOn F K y))

omit [BorelSpace G] in
theorem Patch.at_image (m : x ∈ K) (b : G → ℝ) :
    q.weight b (F x) = b x * sign (r x) := by
  rw [Patch.weight,indicator_of_mem (mem_image_of_mem F m),q.inj.leftInvOn_invFunOn m,
    q.eq x m,mul_comm]

omit [BorelSpace G] in
theorem Patch.extend {g : G → ℝ} (h : ∀ x ∈ K, g (F x) = b x) :
    q.weight b = (F '' K).indicator (fun y => q.a * g y) := by
  funext y
  by_cases n : y ∈ F '' K
  · obtain ⟨x,m,rfl⟩ := n
    rw [q.at_image m,indicator_of_mem (mem_image_of_mem F m),h x m,q.eq x m,mul_comm]
  rw [Patch.weight,indicator_of_notMem n,indicator_of_notMem n]

theorem Patch.measurable (u : Continuous F) (m : Measurable b) : Measurable (q.weight b) := by
  obtain ⟨g,t,h⟩ := lift_data q.compact u q.fits m
  rw [q.extend h]
  exact (measurable_const.mul t).indicator (q.compact.image u).measurableSet

theorem Patch.integral (u : Continuous F) (m : Measurable b) (h : ∀ x ∈ K, ‖b x‖ ≤ M) :
    (∫ y, q.weight b y ∂μ) = ∫ x in K, b x * r x ∂μ := by
  obtain ⟨g,t,z⟩ := lift_data q.compact u q.fits m
  have v : ∀ y ∈ F '' K, ‖g y‖ ≤ M := by
    rintro _ ⟨x,p,rfl⟩
    rw [z x p]
    exact h x p
  have eq := q.count (q.compact.image u)
    (image_subset_iff.mpr (fun x p => (q.fits x p).target)) t ⟨M,v⟩
  rw [q.entire] at eq
  rw [q.extend z,integral_indicator (q.compact.image u).measurableSet,integral_const_mul,← eq]
  exact setIntegral_congr_fun q.compact.measurableSet (fun x p => congrArg (· * r x) (z x p))

theorem Patch.integrable [IsFiniteMeasureOnCompacts μ] (u : Continuous F) (m : Measurable b)
    (h : ∀ x ∈ K, ‖b x‖ ≤ M) : Integrable (q.weight b) μ := by
  obtain ⟨g,t,z⟩ := lift_data q.compact u q.fits m
  have k := q.compact.image u
  rw [q.extend z,integrable_indicator_iff k.measurableSet]
  refine IntegrableOn.of_bound k.measure_lt_top (measurable_const.mul t).aestronglyMeasurable
    (‖q.a‖ * M) ?_
  filter_upwards [ae_restrict_mem k.measurableSet] with y p
  obtain ⟨x,l,rfl⟩ := p
  rw [norm_mul,z x l]
  exact mul_le_mul_of_nonneg_left (h x l) (norm_nonneg _)

theorem Patch.norm (u : Continuous F) (m : Measurable b) (h : ∀ x ∈ K, ‖b x‖ ≤ M) :
    (∫ y, ‖q.weight b y‖ ∂μ) ≤ ∫ x in K, ‖b x * r x‖ ∂μ := by
  let g (y : G) := ‖b (Function.invFunOn F K y)‖
  have v := q.integral u m.norm (M := M) (by simpa only [norm_norm])
  have e : (∫ y, ‖q.weight b y‖ ∂μ) = ‖∫ y, q.weight (fun x => ‖b x‖) y ∂μ‖ := by
    have p : 0 ≤ ∫ y in F '' K, g y ∂μ := integral_nonneg (fun _ => norm_nonneg _)
    have z := (q.compact.image u).measurableSet
    simp only [Patch.weight,norm_indicator_eq_indicator_norm,integral_indicator z,
      norm_mul,integral_const_mul,Real.norm_of_nonneg p,g]
  rw [e,v]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,norm_norm]

end QINilpotent.PaperII.Area
