module

public import QINilpotent.PaperII.Counts.Weight

/-! Compare two signed measures by testing their difference on the
disjoint union. The weights on the two summands need only be
integrable after multiplication by a test function. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G}
    [MeasurableSpace G] [BorelSpace G] {μ ν : Measure G} {r p b : G → ℝ} {a M : ℝ}

variable {A : Type*} [MeasurableSpace A] {ζ : Measure A} {d : A → ℝ} {f : A → G}

omit [Group G] [MetricSpace G] [BorelSpace G] in
theorem left : MeasurableEmbedding (Sum.inl : A → A ⊕ G) := by
  refine ⟨Sum.inl_injective,measurable_inl,fun s m => measurableSet_sum_iff.mpr ⟨?_,?_⟩⟩
  · rwa [Set.preimage_image_eq _ Sum.inl_injective]
  simp [Set.preimage,Set.image]

omit [Group G] [MetricSpace G] [BorelSpace G] in
theorem right : MeasurableEmbedding (Sum.inr : G → A ⊕ G) := by
  refine ⟨Sum.inr_injective,measurable_inr,fun s m => measurableSet_sum_iff.mpr ⟨?_,?_⟩⟩
  · simp [Set.preimage,Set.image]
  rwa [Set.preimage_image_eq _ Sum.inr_injective]

omit [Group G] [MetricSpace G] [BorelSpace G] in
theorem difference (h : Integrable (fun x => b (f x) * d x) ζ)
    (u : Integrable (fun y => b y * p y) μ) :
    let a := fun x => b (Sum.elim f id x) * Sum.elim d (-p) x
    let ν := ζ.map Sum.inl + μ.map Sum.inr
    Integrable a ν ∧ (∫ x, a x ∂ν) = (∫ x, b (f x) * d x ∂ζ) - ∫ y, b y * p y ∂μ := by
  intro a ν
  have l : Integrable a (ζ.map Sum.inl) := left.integrable_map_iff.mpr h
  have r : Integrable a (μ.map Sum.inr) := by
    apply right.integrable_map_iff.mpr
    simpa [a,Function.comp_def] using u.neg
  refine ⟨l.add_measure r,?_⟩
  rw [integral_add_measure l r,left.integral_map,right.integral_map]
  simp [a,integral_neg,sub_eq_add_neg]

theorem transfer (m : Measurable f) (o : IsOpen W)
    (l : ∀ φ : Test e W, Integrable (fun x => φ.val (f x) * d x) ζ)
    (r : ∀ φ : Test e W, Integrable (fun y => φ.val y * p y) μ)
    (eq : ∀ φ : Test e W, (∫ x, φ.val (f x) * d x ∂ζ) = ∫ y, φ.val y * p y ∂μ)
    (cp : IsCompact K) (k : K ⊆ W)
    (me : Measurable b) (bd : ∀ y, ‖b y‖ ≤ M) (z : ∀ y ∉ K, b y = 0) :
    (∫ x, b (f x) * d x ∂ζ) = ∫ y, b y * p y ∂μ := by
  let ν := ζ.map (Sum.inl : A → A ⊕ G) + μ.map Sum.inr
  have a : Vanishes e ν (Sum.elim f id) (Sum.elim d (-p)) W :=
    fun φ => (difference (l φ) (r φ)).2.trans (sub_eq_zero.mpr (eq φ))
  obtain ⟨i,h⟩ := weight a (m.sumElim measurable_id)
    (fun φ => (difference (l φ) (r φ)).1) o cp k me bd z
  rw [integral_add_measure i.left_of_add_measure i.right_of_add_measure,left.integral_map,right.integral_map] at h
  simpa [integral_neg,← sub_eq_add_neg,sub_eq_zero] using h

end QINilpotent.PaperII.Counts
