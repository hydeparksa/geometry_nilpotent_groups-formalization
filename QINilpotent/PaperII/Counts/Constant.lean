module

public import QINilpotent.PaperII.Counts.Transfer
public import QINilpotent.PaperII.Fibres.Windows

/-! The count is characterised by signed pushforward on compact
subsets of an open target. This formulation makes sense before a
representative for the density has been chosen. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G : Type*} [MetricSpace G]
    {F : G → G} {x y : G} {s U W K A B : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a d M : ℝ}

def Constant (μ : Measure G) (F : G → G) (r : G → ℝ) (U W : Set G) (a : ℝ) : Prop :=
  ∀ ⦃K⦄, IsCompact K → K ⊆ W → ∀ ⦃b : G → ℝ⦄, Measurable b →
    (∃ M, ∀ y ∈ K, ‖b y‖ ≤ M) →
    (∫ x in F ⁻¹' K ∩ U, b (F x) * r x ∂μ) = a * ∫ y in K, b y ∂μ

def Local (μ : Measure G) (F : G → G) (r : G → ℝ) : Prop :=
  ∀ ⦃U W⦄, Window F U W → ∃ a : ℝ, Constant μ F r U W a

omit [BorelSpace G] in
theorem Constant.mass (h : Constant μ F r U W a) (k : IsCompact K) (s : K ⊆ W) :
    (∫ x in F ⁻¹' K ∩ U, r x ∂μ) = a * μ.real K := by
  simpa only [one_mul,setIntegral_const,smul_eq_mul,mul_one] using
    h k s (measurable_const (a := (1:ℝ))) ⟨1,by simp⟩

omit [BorelSpace G] in
theorem Constant.mono (h : Constant μ F r U W a) (s : A ⊆ W) : Constant μ F r U A a :=
  fun _ k t => h k (t.trans s)

variable {L : Type*} [Group G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} [IsFiniteMeasureOnCompacts μ]

theorem of_tests (m : Measurable F) (o : IsOpen W)
    (l : ∀ φ : Test e W, Integrable (fun x => φ.val (F x) * r x) (μ.restrict U))
    (eq : ∀ φ : Test e W, (∫ x in U, φ.val (F x) * r x ∂μ) = ∫ y, φ.val y * a ∂μ) :
    Constant μ F r U W a := by
  intro K cp k b me cb
  obtain ⟨M,bd⟩ := cb
  have v : ∀ y, ‖K.indicator b y‖ ≤ max M 0 := by
    intro y
    by_cases h : y ∈ K
    · rw [indicator_of_mem h]
      exact le_max_of_le_left (bd y h)
    simp [h]
  have z := transfer (p := fun _ => a) m o l
    (fun φ => ((test_cont φ).integrable_of_hasCompactSupport (test_compact φ)).mul_const a)
    eq cp k (me.indicator cp.measurableSet) v (fun _ n => indicator_of_notMem n _)
  have w : (fun x => K.indicator b (F x) * r x) =
      (F ⁻¹' K).indicator (fun x => b (F x) * r x) := by
    funext x
    exact (congrArg (· * r x) (indicator_comp_right (g := b) F).symm).trans
      (indicator_mul_left _ (b ∘ F) r).symm
  rw [w,integral_indicator (cp.measurableSet.preimage m),restrict_restrict (cp.measurableSet.preimage m),
    integral_mul_const,integral_indicator cp.measurableSet,mul_comm _ a] at z
  exact z

end QINilpotent.PaperII.Counts
