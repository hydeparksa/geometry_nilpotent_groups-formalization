module

public import QINilpotent.PaperII.Flow.Times
public import QINilpotent.PaperII.Weak.LocalPairing

/-! Transport of smooth tests against a locally integrable density.
The bound on the derivative uses properness of the embedding and
the common compact set from the inverse flow. -/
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

theorem moving (h : Moves e i d j π P v Φ) (K : Stratified d D' j c')
    (b : Graph H d j π A P) (a : IsClosedEmbedding f) (l : LocallyIntegrable ρ μ)
    (p : Weak.smooth d φ) (c : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, φ (Φ (s,f x)) * ρ x ∂μ)
      (∫ x, generator e i d j π P v φ (Φ (t,f x)) * ρ x ∂μ) t := by
  let ψ := generator e i d j π P v φ
  have ps : Continuous ψ := b.continuous (K := K) v p
  have pc : HasCompactSupport ψ := c.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (support (K := K) e i π P v p)
  have it {g : N → ℝ} (q : Continuous g) (r : HasCompactSupport g) (s : ℝ) :
      Integrable (fun x => g (Φ (s,f x)) * ρ x) μ :=
    l.integrable_smul_left_of_hasCompactSupport
      (q.comp ((h.closed K s).comp a).continuous) (r.comp_isClosedEmbedding ((h.closed K s).comp a))
  obtain ⟨U,cu,w⟩ := h.window K pc t
  have cp := a.isCompact_preimage cu
  obtain ⟨C,hC⟩ := pc.exists_bound_of_continuous ps
  have int : Integrable ((f ⁻¹' U).indicator fun x => C * ‖ρ x‖) μ := by
    rw [integrable_indicator_iff cp.measurableSet]
    have hi : Integrable ρ (μ.restrict (f ⁻¹' U)) := l.integrableOn_isCompact cp
    exact hi.norm.const_mul C
  have bound : ∀ᵐ x ∂μ, ∀ s ∈ closedBall t 1,
      ‖ψ (Φ (s,f x)) * ρ x‖ ≤ (f ⁻¹' U).indicator (fun z => C * ‖ρ z‖) x := by
    filter_upwards with x s hs
    by_cases hx : x ∈ f ⁻¹' U
    · rw [indicator_of_mem hx,norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · rw [indicator_of_notMem hx,w s hs _ hx,zero_mul,norm_zero]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x => φ (Φ (s,f x)) * ρ x) (F' := fun s x => ψ (Φ (s,f x)) * ρ x)
    (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s => (it p.continuous c s).aestronglyMeasurable)
    (it p.continuous c t) (it ps pc t).aestronglyMeasurable bound int
    (ae_of_all _ fun x s _ => (h.deriv (K := K) p (f x) s).mul_const (ρ x))).2

def Stationary (e : ExpChart G L) (i : V →ₗ[ℝ] L) (d : ExpChart N M) (j : E →ₗ[ℝ] M)
    (π : N →* G) (P : G → E) (μ : Measure G) (f : G → N) (ρ : G → ℝ) : Prop :=
  ∀ v (φ : N → ℝ), Weak.smooth d φ → HasCompactSupport φ →
    (∫ x, generator e i d j π P v φ (f x) * ρ x ∂μ) = 0

theorem invariant (h : Moves e i d j π P v Φ) (K : Stratified d D' j c')
    (b : Graph H d j π A P) (a : IsClosedEmbedding f) (l : LocallyIntegrable ρ μ)
    (w : Stationary e i d j π P μ f ρ) (p : Weak.smooth d φ) (c : HasCompactSupport φ)
    (t : ℝ) : (∫ x, φ (Φ (t,f x)) * ρ x ∂μ) = ∫ x, φ (f x) * ρ x ∂μ := by
  have der (s : ℝ) : HasDerivAt (fun r => ∫ x, φ (Φ (r,f x)) * ρ x ∂μ) 0 s := by
    have z := w v _ (h.smooth s p) (c.comp_isClosedEmbedding (h.closed K s))
    simp only [h.commute (K := K) p] at z
    exact z ▸ moving h K b a l p c s
  simpa only [smul_zero,add_zero,h.zero] using primitive_constant der t

end QINilpotent.PaperII.Flow
