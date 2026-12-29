module

public import QINilpotent.PaperII.Leaf.Select

/-! The image-plane weight on the faces of one box is a
function of the image point, up to a null set on each face.
The assertion only concerns points with non-zero tangential minor. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] {f g : E → W} {k l : ℝ≥0}
    {ι : Type*} [Countable ι] [Nonempty ι] {F : ι → E → W}
    {U : ι → Set E} {a : ι → E → ℝ} {M : ℝ}

theorem factor (hf : ∀ i, ∃ k, LipschitzWith k (F i)) (ms : ∀ i, MeasurableSet (U i))
    (df : ∀ i, ∀ x ∈ U i, DifferentiableAt ℝ (F i) x)
    (inj : ∀ i, ∀ x ∈ U i, Function.Injective (fderiv ℝ (F i) x))
    (ma : ∀ i, Measurable (a i)) (bd : ∀ i x, ‖a i x‖ ≤ M)
    (same : ∀ i, ∀ x ∈ U i, ∀ j, ∀ y ∈ U j,
      plane (F i) x = plane (F j) y → a i x = a j y) :
    ∃ b : W → ℝ, Measurable b ∧ (∀ y, ‖b y‖ ≤ M) ∧
      ∀ i, ∀ᵐ x ∂μ, x ∈ U i → b (F i x) = a i x := by
  choose P hp left using fun i => atlas (df i) (inj i)
  choose K lip using hf
  let q (j : ι × ℕ) := P j.1 j.2
  have c (j : ι × ℕ) : Continuous (q j) := (hp j.1 j.2).choose_spec.continuous
  let V (j : ι × ℕ) := {y | q j y ∈ U j.1 ∧ F j.1 (q j y) = y}
  have mv (j) : MeasurableSet (V j) := ((ms j.1).preimage (c j).measurable).inter
    (measurableSet_eq_fun ((lip j.1).continuous.comp (c j)).measurable measurable_id)
  obtain ⟨b,mb,sel⟩ := select (u := fun (j : ι × ℕ) y => a j.1 (q j y)) mv
    fun j => (ma j.1).comp (c j).measurable
  refine ⟨b,mb,fun y => ?_,fun i => ?_⟩
  · obtain ⟨j,r,_⟩ := sel y
    rw [r]
    exact bd _ _
  have g : ∀ᵐ x ∂μ, ∀ j : ι × ℕ, F i x ∈ V j → x ∈ U i →
      plane (F i) x = plane (F j.1) (q j (F i x)) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [overlap (μ := μ) (lip i) (lip j.1).continuous
      (hp j.1 j.2).choose_spec] with x h using
      fun t r => h t.2 (df _ _ t.1) (inj _ _ r)
  filter_upwards [g] with x h
  intro hx
  obtain ⟨j,r,s⟩ := sel (F i x)
  obtain ⟨n,t⟩ := left i x hx
  have w : F i x ∈ V j := s ⟨(i,n),show P i n (F i x) ∈ U i ∧ F i (P i n (F i x)) = _
    from by rw [t]; exact ⟨hx,rfl⟩⟩
  exact r.trans (same i x hx j.1 _ w.1 (h j w hx)).symm

end QINilpotent.PaperII.Leaf
