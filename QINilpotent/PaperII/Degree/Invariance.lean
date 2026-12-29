module

public import QINilpotent.PaperII.Degree.Comparison

/-! Homotopy invariance of the signed integral. Joint continuity and
a uniform properness bound suffice. Neither a uniform Lipschitz bound
nor differentiability in the parameter is needed. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {T : Type*} [TopologicalSpace T] {P : T → G → G}

def uniformlyProper (P : T → G → G) : Prop :=
  ∀ s : Set G, IsCompact s → ∃ K : Set G, IsCompact K ∧ ∀ t, P t ⁻¹' s ⊆ K

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] in
theorem uniformlyProper_of_inverse [CompactSpace T] {Q : T → G → G}
    (hi : ∀ t x, Q t (P t x) = x) (hc : Continuous (Function.uncurry Q)) :
    uniformlyProper P := by
  intro s hs
  refine ⟨_,(isCompact_univ.prod hs).image hc,fun t x hx => ?_⟩
  exact ⟨(t,P t x),⟨mem_univ _,hx⟩,hi t x⟩

omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ L] [NormedSpace ℝ L] in
theorem uniform_family {A : T → L → L} (h : Continuous (Function.uncurry A)) (t : T)
    {K : Set L} (hk : IsCompact K) : TendstoUniformlyOn A (A t) (𝓝 t) K := by
  have ht : TendstoLocallyUniformly A (A t) (𝓝 t) := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro x
    rw [← nhds_prod_eq]
    have l := (h.comp ((continuous_const (y := t)).prodMk continuous_snd)).tendsto (t,x)
    exact (l.prodMk_nhds (h.tendsto (t,x))).mono_right (nhds_le_uniformity _)
  exact tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk |>.mp
    ht.tendstoLocallyUniformlyOn

include H in
theorem signed_invariant [PreconnectedSpace T] (hf : ∀ t, LocallyLipschitz (P t))
    (hc : Continuous (Function.uncurry P)) (hp : uniformlyProper P) (η : Kernel e) (s t : T) :
    signedIntegral μ e D (P s) η = signedIntegral μ e D (P t) η := by
  obtain ⟨K,hK,sub⟩ := hp _ (test_compact η).isCompact
  obtain ⟨χ,hχ⟩ := plateau e hK
  have cov (u : T) : covers (P u) χ η := fun x hx => hχ x (sub u hx)
  let A (u : T) := inChart e (P u)
  have ha : Continuous (Function.uncurry A) := e.exp.symm.continuous.comp
    (hc.comp (continuous_fst.prodMk (e.exp.continuous.comp continuous_snd)))
  suffices h : IsLocallyConstant (fun u => signedIntegral μ e D (P u) η) from
    h.apply_eq_of_preconnectedSpace s t
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro u
  obtain ⟨ε,pos,h⟩ := comparison H μ (hf u) (cov u)
  have c := uniform_family ha u ((value_compact χ).fderiv ℝ).isCompact
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp c ε pos] with v hv
  exact h _ (hf v) (cov v) fun x hx => by rw [dist_comm]; exact hv x hx

def hasDegree (μ : Measure G) (e : ExpChart G L) (D : Dilations G) (F : G → G) (a : ℝ) :=
  ∀ η : Kernel e, signedIntegral μ e D F η = a * ∫ x, η.val x ∂μ

include H in
theorem degree_invariant [PreconnectedSpace T] (hf : ∀ t, LocallyLipschitz (P t))
    (hc : Continuous (Function.uncurry P)) (hp : uniformlyProper P) (s t : T) {a : ℝ}
    (h : hasDegree μ e D (P s) a) : hasDegree μ e D (P t) a := by
  intro η
  rw [signed_invariant H μ hf hc hp η t s,h η]

end QINilpotent.PaperII.Degree
