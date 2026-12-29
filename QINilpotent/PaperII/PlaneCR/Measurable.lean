module

public import QINilpotent.PaperII.PlaneCR.Fubini

/-! Joint measurability of the Cauchy representatives allows the
interchange of the two almost-everywhere quantifiers. Exceptional
sets for a fixed representative may also be pulled onto the planes. -/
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

omit [SFinite μ] [IsMulRightInvariant μ] in
theorem representative_measurable (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (h : Measurable m) (R : ℝ) :
    Measurable (fun p : G × ℂ => representative e i T m R p.1 p.2) := by
  let f (p : (G × ℂ) × ℝ) := boundary e i T m R p.1.2 (p.1.1,p.2)
  have a : Measurable f := by
    have c := (continuous_circleMap 0 R).measurable
    have d : Measurable (deriv (circleMap 0 R)) := by
      simp only [funext (deriv_circleMap 0 R)]
      exact c.mul measurable_const
    refine Measurable.mul ?_ ((h.comp (action_cont e i T).measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk (c.comp measurable_snd)))
    exact measurable_const.mul ((d.comp measurable_snd).mul
      (((c.comp measurable_snd).sub (measurable_snd.comp measurable_fst)).inv))
  exact (a.stronglyMeasurable.integral_prod_right' (ν := volume.restrict angles)).measurable

theorem on_planes (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) (R : ℝ)
    {P : G → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R), P (sheet e i T x z) := by
  obtain ⟨N,t,m,q⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have n : ∀ᵐ x ∂μ, x ∉ N := by simpa [ae_iff] using q
  have a : ∀ᵐ x ∂μ, ∀ᵐ z ∂volume.restrict (ball (0:ℂ) R), sheet e i T x z ∉ N := by
    apply (ae_ae_comm (p := fun x z => sheet e i T x z ∉ N)
      (m.compl.preimage (action_cont e i T).measurable)).mpr
    exact ae_of_all _ fun z =>
      (measurePreserving_mul_right μ (e.exp (i (T z)))).quasiMeasurePreserving.ae n
  exact a.mono fun _ b => b.mono fun _ c => by_contra fun d => c (t d)

end QINilpotent.PaperII.PlaneCR
