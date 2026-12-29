module

public import QINilpotent.PaperII.Area.Formula

/-! Paper II, Lemma flux:div. The hypothesis refers to the literal
sum of signs over the fibre. Its locally constant representatives
give the signed densities required by the jump argument. -/
@[expose] public section
namespace QINilpotent.PaperII.Area
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Counts Crossing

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
    {K A : Set G} {r : G → ℝ} {M : ℝ}

def LocallyConstantCounts (μ : Measure G) (F : G → G) (r : G → ℝ) (s : Set G) : Prop :=
  ∀ ⦃U⦄, IsOpen U → IsCompact (closure U) → ∃ n : G → ℝ,
    (∀ y ∉ F '' frontier U, ∀ᶠ z in 𝓝 y, n z = n y) ∧
    ∀ᵐ y ∂μ, y ∉ F '' frontier U → count F r (s ∩ U) y = n y

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem on_window (h : LocallyConstantCounts μ F r s) (w : Window F U W) :
    ∃ a : ℝ, ∀ᵐ y ∂μ, y ∈ W → count F r (s ∩ U) y = a := by
  obtain ⟨n,k,t⟩ := h w.source w.compact
  have b (y) (m : y ∈ W) : y ∉ F '' frontier U := by
    rintro ⟨x,p,rfl⟩
    exact w.avoids x p m
  have q : IsLocallyConstant (fun y : W => n y.val) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    exact continuous_subtypeVal.continuousAt.eventually (k _ (b y y.property))
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp w.connected.2
  obtain ⟨y0,m0⟩ := w.connected.nonempty
  refine ⟨n y0,?_⟩
  filter_upwards [t] with y a m
  exact (a (b y m)).trans (q.apply_eq_of_preconnectedSpace ⟨y,m⟩ ⟨y0,m0⟩)

theorem of_count (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s) (w : Window F U W)
    {d : ℝ} (a : ∀ᵐ y ∂μ, y ∈ W → count F (signed e D F) (s ∩ U) y = d) :
    Constant μ F (s.indicator (signed e D F)) U W d := by
  refine of_tests (e := e) l.continuous.measurable w.target ?_ ?_
  · intro φ
    exact (((signed_local H μ l).indicator m).continuous_mul
      ((test_cont φ).comp l.continuous)).integrableOn_isCompact w.compact |>.mono_set subset_closure
  intro φ
  have k := w.compact.of_isClosed_subset isClosed_closure (closure_mono
    (show s ∩ U ⊆ U from inter_subset_right))
  obtain ⟨M,q⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  have z := Area.density H l j (m.inter w.source.measurableSet) k
    (test_cont φ).measurable (M := M) (fun _ _ => q _)
  rw [← restrict_restrict m,← integral_indicator m] at z
  simp only [indicator_mul_right] at z
  refine z.trans (integral_congr_ae ?_)
  filter_upwards [a] with y p
  by_cases n : y ∈ W
  · rw [p n]
  rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport φ.val from fun p => n (test_support φ p)),
    zero_mul,zero_mul]

theorem flux_div (H : Stratified e D i c) (l : LocallyLipschitz F)
    (j : ∀ᵐ x ∂μ, signed e D F x ≠ 0) (m : MeasurableSet s)
    (h : LocallyConstantCounts μ F (signed e D F) s) : Law H μ F s := by
  apply Jumps.divergence H l j m
  intro U W w
  obtain ⟨a,p⟩ := on_window h w
  exact ⟨a,of_count H l j m w p⟩

end QINilpotent.PaperII.Area
