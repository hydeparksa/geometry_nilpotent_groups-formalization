module

public import QINilpotent.PaperII.ShortArea.Series

/-! On a relatively compact set the regular portion of almost every fibre is finite. Each patch through the target contributes a unit to the absolute sum. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Stratified Admissible Fibres Crossing Area
theorem ae_summable {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Countable I]
    {f : I → X → ℝ} (m : ∀ i, Measurable (f i)) (l : ∀ i, Integrable (f i) μ)
    (s : Summable fun i => ∫ y, ‖f i y‖ ∂μ) :
    ∀ᵐ y ∂μ, Summable (fun i => ‖f i y‖₊) := by
  have int : (∫⁻ y, ∑' i, ‖f i y‖ₑ ∂μ) ≠ (⊤ : ℝ≥0∞) := by
    rw [lintegral_tsum (fun i => (m i).eNorm.aemeasurable)]
    simp_rw [← fun i => ofReal_integral_norm_eq_lintegral_eNorm (l i)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) s]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum (fun i => (m i).eNorm)) int] with y hy
  exact ENNReal.tsum_coe_ne_top_iff_summable.mp hy.ne

theorem finite_large {I : Type*} {f : I → ℝ≥0} (s : Summable f) :
    {i | f i < 1}ᶜ.Finite := by
  have sr : Summable (fun i => (f i : ℝ)) := NNReal.summable_coe.mpr s
  have q : Set.Iio (1:ℝ) ∈ 𝓝 (0:ℝ) := Iio_mem_nhds zero_lt_one
  have t := sr.tendsto_cofinite_zero q
  exact Filter.mem_cofinite.mp t

namespace Pieces
variable {G : Type*} [Group G] [MetricSpace G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} {F : G → G} {r b : G → ℝ} {s : Set G}
    (P : Pieces μ F r s (fun _ => 1))

omit [BorelSpace G] in
theorem finite_at {y : G} (h : ∀ x ∈ s, F x = y → ∃ j : P.parts, x ∈ j.val)
    (u : Summable (fun i => ‖(P.patch i).weight (fun _ => 1) y‖₊)) :
    (preimages F s y).Finite := by
  let Z := {i : P.parts | y ∈ F '' i.val}
  have z : Z.Finite := by
    refine (finite_large u).subset ?_
    rintro i ⟨x,m,rfl⟩
    change ¬ ‖(P.patch i).weight (fun _ => 1) (F x)‖₊ < 1
    rw [(P.patch i).at_image m,one_mul]
    rcases (P.regular i x m).lt_or_gt with p | p
    · simp [Crossing.sign_neg p]
    · simp [Crossing.sign_pos p]
  have sub : preimages F s y ⊆ (fun i : P.parts => Function.invFunOn F i.val y) '' Z := by
    rintro x ⟨a,t⟩
    obtain ⟨i,m⟩ := h x a t
    refine ⟨i,⟨x,m,t⟩,?_⟩
    rw [← show F x = y from t]
    exact (P.patch i).inj.leftInvOn_invFunOn m
  exact (z.image _).subset sub

include P in
theorem finite (D : Dilations G) (l : LocallyLipschitz F)
    (k : IsCompact (closure s)) (t : IntegrableOn r s μ)
    [SecondCountableTopology G] [IsHaarMeasure μ] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] : ∀ᵐ y ∂μ, (preimages F s y).Finite := by
  let : Countable P.parts := P.countable.to_subtype
  have z := P.norm_sum l.continuous measurable_const (by simpa only [one_mul])
  have a (i) := (P.patch i).integrable l.continuous measurable_const (P.bounded i).choose_spec
  have d := ae_summable (fun i => (P.patch i).measurable l.continuous measurable_const) a z
  filter_upwards [Area.avoid D l k P.cover,d] with y h u
  exact P.finite_at h u

end Pieces

end QINilpotent.PaperII.Short
