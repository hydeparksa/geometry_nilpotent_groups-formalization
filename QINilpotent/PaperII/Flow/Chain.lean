module

public import QINilpotent.PaperII.Flow.Transport
public import QINilpotent.PaperII.Fibres.Identity

/-! Testing admissibility through an embedding. The chain rule needs
only ordinary line derivatives along a basis and the horizontal
velocity of Lipschitz curves in the target. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    {Φ : ℝ × N → N}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {f : G → N} {ρ : G → ℝ} {φ : N → ℝ} {s : Set G}
    [IsHaarMeasure μ] [SecondCountableTopology G] [LocallyCompactSpace G]
    [IsIsometricSMul G G] [LocallyCompactSpace N] [IsIsometricSMul N N]
    {k l : ℝ≥0}

theorem chain (H : Stratified e D i c) (K : Stratified d D' j c')
    (μ : Measure G) [IsHaarMeasure μ] (a : LocallyLipschitz f) {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : N → Y} (p : Weak.smooth d g) :
    ∀ᵐ x ∂μ, diff e i (g ∘ f) x = (gradient d g (f x)).toLinearMap.comp
      (j.comp (diff e i (K.horizontal.p ∘ f) x)) := by
  obtain ⟨_,q⟩ := K.horizontal.proj_lip
  filter_upwards [basis_ae H μ (q.locallyLipschitz.comp a)] with x h
  apply (finBasis ℝ V).ext
  intro r
  let v := finBasis ℝ V r
  have b := K.lift_velocity (f := fun t : ℝ => f (x * e.exp (t • i v)))
    (a.comp (H.line_local x v)) (h r)
  have z := K.velocity_eval p b
  rw [diff_basis]
  simpa only [zero_smul,e.zero,mul_one] using! z.deriv

def Tangent (H : Stratified e D i c) (K : Stratified d D' j c') (μ : Measure G)
    (f : G → N) (π : N →* G) (P : G → E) (s : Set G) : Prop :=
  ∀ᵐ x ∂μ, x ∈ s → diff e i (K.horizontal.p ∘ f) x =
    (diff e i P (π (f x))).comp (H.pansuBlock (π ∘ f) x)

theorem stationary (a : LocallyLipschitz f) (b : IsClosedEmbedding f)
    (w : Law H μ (π ∘ f) s) (h : Tangent H K μ f π P s) :
    Stationary e i d j π P (μ.restrict s) f (signed e D (π ∘ f)) := by
  intro v φ p c
  refine Eq.trans (integral_congr_ae ?_) (w.test v ((local_smooth K p).comp a)
    (c.comp_isClosedEmbedding b))
  filter_upwards [ae_restrict_of_ae h,ae_restrict_of_ae (chain H K μ a p),
    ae_restrict_mem w.measurable] with x u z m
  rw [z,u m]
  simp only [generator,LinearMap.comp_apply,H.block_cofactor w.lip,map_smul,
    ContinuousLinearMap.coe_coe,smul_eq_mul,mul_comm]

theorem tangent_of_match (a : LocallyLipschitz f) (w : Law H μ (π ∘ f) s)
    (p : Weak.smooth e P) (r : ∀ᵐ x ∂μ, x ∈ s → K.horizontal.p (f x) = P (π (f x))) :
    Tangent H K μ f π P s := by
  obtain ⟨_,q⟩ := K.horizontal.proj_lip
  have t := diff_agree H μ (q.locallyLipschitz.comp a) ((local_smooth H p).comp w.lip)
  filter_upwards [t,H.ae_pansu μ w.lip,r] with x u z l m
  rw [u (l m),diff_pansu H w.lip z p,diff_smooth H.smooth i p]
  rfl

end QINilpotent.PaperII.Flow
