module

public import QINilpotent.PaperII.Rows.Approx
public import QINilpotent.PaperII.Forms.LocalField

/-! Approximation of the coefficients of a local field by smooth tests,
in integral norm on a fixed compact set. -/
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

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem smooth_test (H : Stratified e D i c) (h : LocalField μ a) (hs : IsCompact s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ φ : Kernel e, (∫ x, ‖s.indicator a x - φ.val x‖ ∂μ) < ε := by
  classical
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_log e D μ H.smooth
  obtain ⟨C,c⟩ := h.bound s hs
  let u := h.measurable.mk a
  let S := s ∩ {x | ‖u x‖ ≤ C}
  let b := S.indicator u
  have m : Measurable u := h.measurable.stronglyMeasurable_mk.measurable
  have hb : Measurable b :=
    m.indicator (hs.measurableSet.inter (measurableSet_le m.norm measurable_const))
  have eq : s.indicator a =ᵐ[μ] b := by
    filter_upwards [h.measurable.ae_eq_mk] with x hx
    by_cases z : x ∈ s
    · have e : x ∈ S := ⟨z,by change ‖u x‖ ≤ _; rw [← show a x = u x from hx]; exact c x z⟩
      exact (indicator_of_mem z _).trans (hx.trans (indicator_of_mem e _).symm)
    · exact (indicator_of_notMem z _).trans
        (indicator_of_notMem (show x ∉ S from fun r => z r.1) u).symm
  have cp : HasCompactSupport b := hs.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (support_indicator_subset.trans inter_subset_left) hs.isClosed)
  have bd : Leaf.Bounded (b ∘ e.exp) := by
    refine ⟨hb.comp e.exp.measurable,max C 0,fun x => ?_⟩
    change ‖S.indicator u (e.exp x)‖ ≤ _
    by_cases hx : e.exp x ∈ S
    · rw [indicator_of_mem hx]
      exact le_trans hx.2 (le_max_left ..)
    rw [indicator_of_notMem hx,norm_zero]
    exact le_max_right ..
  obtain ⟨g,sm,cg,err⟩ := bd.approx (cp.comp_homeomorph _) (μ.map e.exp.symm) he
  let φ : Kernel e := ofChart g sm cg (by simp)
  refine ⟨φ,?_⟩
  rw [integral_congr_ae (show (fun x => ‖s.indicator a x - φ.val x‖) =ᵐ[μ]
    fun x => ‖b x - φ.val x‖ from eq.mono fun x p => by simp only [p]),integral_chart μ e]
  have z (x : L) : φ.val (e.exp x) = g x := value_ofChart sm cg _ x
  simp_rw [z]
  exact err

end QINilpotent.PaperII.Admissible
