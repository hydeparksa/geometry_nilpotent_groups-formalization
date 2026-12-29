module

public import QINilpotent.PaperII.Fibres.Windows

/-! A vanishing signed pushforward detects the original density
almost everywhere on the controlled fibres of each window. -/
@[expose] public section
namespace QINilpotent.PaperII.Fibres
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {F : G → G} {x : G} {s U W K : Set G} {n : ℕ}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {r : G → ℝ}
    [SecondCountableTopology G] [LocallyCompactSpace G] [IsHaarMeasure μ]

omit [BorelSpace G] [Group G] [SecondCountableTopology G] [LocallyCompactSpace G] [IsHaarMeasure μ] in
theorem restrict_int {Z : Type*} [NormedAddCommGroup Z] {g : G → Z}
    (cp : IsCompact (closure U)) (s : Set G) (a : LocallyIntegrable g μ) :
    Integrable g (μ.restrict (s ∩ U)) :=
  (a.integrableOn_isCompact cp).mono_set (inter_subset_right.trans subset_closure)

theorem Window.recover (w : Window F U W) (cf : Continuous F)
    (m : MeasurableSet s) (a : LocallyIntegrable r μ) (h : Vanishes e (μ.restrict (s ∩ U)) F r W) :
    ∀ᵐ x ∂μ, x ∈ s → Fits F U W x → r x = 0 := by
  let ν := μ.restrict (s ∩ U)
  have t (φ : Test e W) : Integrable (fun x => φ.val (F x) * r x) ν :=
    restrict_int w.compact _ (a.continuous_mul ((test_cont φ).comp cf))
  have p := m.inter w.source.measurableSet
  have u : ∀ᵐ x ∂ν, x ∈ U := (ae_restrict_mem p).mono fun _ q => q.2
  have z := h.centred cf t (restrict_int w.compact _ a).locallyIntegrable w.target u
  filter_upwards [(ae_restrict_iff' p).mp z] with x hx
  exact fun b k => hx ⟨b,k.source⟩ k.target k.controls

theorem Window.cancel (w : Window F U W) (cf : Continuous F) (m : MeasurableSet s)
    (a : LocallyIntegrable r μ) (j : ∀ᵐ x ∂μ, r x ≠ 0) {g : G → ℝ} (cg : Continuous g)
    (h : Vanishes e (μ.restrict (s ∩ U)) F (fun x => g x * r x) W) :
    ∀ᵐ x ∂μ, x ∈ s → Fits F U W x → g x = 0 := by
  filter_upwards [w.recover cf m (a.continuous_mul cg) h,j] with x b n
  exact fun l z => (mul_eq_zero.mp (b l z)).resolve_right n

end QINilpotent.PaperII.Fibres
