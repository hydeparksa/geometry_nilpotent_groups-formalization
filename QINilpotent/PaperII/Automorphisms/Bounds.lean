module

public import QINilpotent.PaperII.Automorphisms.Stationary

/-! A compact range for the first block and its inverse.
The automorphism at a bilipschitz Pansu point realises the full
differential used to evaluate a homology test. -/
@[expose] public section
namespace QINilpotent.PaperII.Variation
open Module NNReal MeasureTheory Filter Topology Metric Set Cartan NormedSpace
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    {A : L →L[ℝ] L}
    [FiniteDimensional ℝ V]
    {M : Subgroup (V ≃ₗ[ℝ] V)} {a : V ≃ₗ[ℝ] V} {m : ℝ}
    {ι : Type*} [Fintype ι] (v : Basis ι ℝ V)
    (N : Submodule ℝ (EuclideanSpace ℝ (ι × ι)))
    {P : (L →L[ℝ] L) → ℝ}
    {K J : ℝ≥0} {B : G ≃ G} {x : G}
    [LocallyCompactSpace G] [IsIsometricSMul G G]

omit [LocallyCompactSpace G] in
theorem block_operator {F : G → G} (hf : LipschitzWith K F)
    (h : blockAt H.horizontal F x a.toLinearMap) :
    (H.pansuBlock F x).toContinuousLinearMap = operator a := by
  obtain ⟨U,lim,_,hl⟩ := h
  ext y
  change H.first (pansu e D F x (i y)) = a y
  rw [lim.pansu_eq (lim.tangent.lip hf).continuous,H.log_lift (a := a.toLinearMap)
    (lim.tangent.lip hf).continuous hl,H.first_incl]
  rfl

omit [FiniteDimensional ℝ V] in
theorem block_realises (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (h : blockAt H.horizontal B x a.toLinearMap) :
    Realises H a (pansu e D B x) := by
  obtain ⟨U,lim,gr,hl⟩ := h
  let W := MulEquiv.ofBijective U (lim.bijective hf hi)
  have hc := (lim.tangent.lip hf).continuous
  refine ⟨W,⟨⟨hc,((limitAt.symm (A := W) lim hi).tangent.lip hi).continuous,gr⟩,hl⟩,fun y => ?_⟩
  rw [lim.pansu_eq hc]
  exact e.exp_logHom e U hc y

theorem block_bounds (K J : ℝ≥0) :
    ∀ᶠ m : ℝ in atTop, ∀ B : G ≃ G, LipschitzWith K B → LipschitzWith J B.symm →
      ∀ x a, blockAt H.horizontal B x (LinearEquiv.toLinearMap a) → InBounds m a := by
  obtain ⟨U,_,hu⟩ := Energy.block_bound H K
  obtain ⟨W,_,hw⟩ := Energy.block_bound H J
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop W] with m u w
  intro B hf hi x a h
  constructor
  · rw [← block_operator H hf h]
    exact (hu B hf x).trans u
  · rw [← block_operator H hi (h.symm hf hi)]
    exact (hw B.symm hi (B x)).trans w

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [SecondCountableTopology G]

theorem HasTests.ae_bound (h : HasTests H v N M) (hm : ContainsComponent H M) (K J : ℝ≥0) :
    ∃ (P : (L →L[ℝ] L) → ℝ) (C : ℝ), HomologyTest e D P ∧ Stationary e i P ∧
      P (ContinuousLinearMap.id ℝ L) = 0 ∧ 0 < C ∧
      ∀ B : G ≃ G, Energy.Admissible μ H.horizontal M K J B →
        ∀ᵐ x ∂μ, ‖Energy.normalPart v N (Energy.gradient H B x)‖^2 ≤ C * P (pansu e D B x) := by
  obtain ⟨m,⟨P,hp⟩,h1,hb⟩ := (h.and ((eventually_gt_atTop 1).and (block_bounds H K J))).exists
  obtain ⟨C,hc,c⟩ := hp.bound
  refine ⟨P,C,hp.test,hp.stationary H v N hm h1,hp.zero,hc,fun B f => ?_⟩
  filter_upwards [f.blocks,H.ae_pansu μ f.lip.locallyLipschitz] with x hx d
  obtain ⟨a,ha,hd⟩ := hx
  rw [Energy.gradient,block_operator H f.lip hd]
  exact c a ha (hb B f.lip f.inv x a hd) _ (block_realises H f.lip f.inv hd)
    ((Degree.red_orientation H μ f.lip f.inv).1 f.degree x d)

end QINilpotent.PaperII.Variation
