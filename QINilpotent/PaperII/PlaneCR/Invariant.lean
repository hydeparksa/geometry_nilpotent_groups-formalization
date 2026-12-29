module

public import QINilpotent.PaperII.PlaneCR.Representative

/-! If a density is essentially constant on the translated discs
through almost all base points, each test pairing is constant in
the parameter. The constant on a disc need not be chosen measurably. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsMulRightInvariant μ] [SFinite μ]
    {m n : G → ℂ}

def Fixed (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (R : ℝ) (x : G) : Prop :=
  ∃ a : ℂ, ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R), m (sheet e i T x z) = a

omit [IsMulRightInvariant μ] in
theorem fixed_pair (r : 0 < R) (o : IsOpen U) (h : Measurable m)
    (f : ∀ᵐ x ∂μ, x ∈ U → Fixed e i T m R x) (φ : Test e U) :
    ∃ a : ℂ, ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R), pair μ e i T φ.val m z = a := by
  let ν := (volume : Measure ℂ).restrict (ball 0 R)
  have : NeZero ν := ⟨mt Measure.restrict_eq_zero.mp
    (isOpen_ball.measure_ne_zero _ ⟨_,mem_ball_self r⟩)⟩
  let S (x : G) (p : ℂ × ℂ) := x ∈ U → m (sheet e i T x p.1) = m (sheet e i T x p.2)
  have a := h.comp (action_cont e i T).measurable
  have b : MeasurableSet {q : G × (ℂ × ℂ) | S q.1 q.2} :=
    (o.measurableSet.preimage measurable_fst).imp (measurableSet_eq_fun
      (a.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (a.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have g : ∀ᵐ p ∂ν.prod ν, ∀ᵐ x ∂μ, S x p := by
    apply (ae_ae_comm (p := S) b).mp
    filter_upwards [f] with x fx
    by_cases t : x ∈ U
    · obtain ⟨v,q⟩ := fx t
      filter_upwards [quasiMeasurePreserving_fst.ae q,quasiMeasurePreserving_snd.ae q]
        with p l k using fun _ => l.trans k.symm
    exact ae_of_all _ fun _ p => (t p).elim
  obtain ⟨z,t⟩ := (ae_ae_of_ae_prod g).exists
  refine ⟨pair μ e i T φ.val m z,?_⟩
  filter_upwards [t] with u eq
  apply integral_congr_ae
  filter_upwards [eq] with x y
  by_cases n : x ∈ U
  · exact congrArg (φ.val x • ·) (y n).symm
  have d := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ.val from
    fun t => n (test_support φ t))
  simp [d]

end QINilpotent.PaperII.PlaneCR
