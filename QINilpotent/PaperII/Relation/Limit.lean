module

public import QINilpotent.PaperII.Relation.Bounds

/-! At a point where the first block exists, the inverse
differential cancels it. Smooth target coordinates therefore recover
the desired constant source covector. -/
@[expose] public section
namespace QINilpotent.PaperII.Relation
open Module Filter Topology Set Metric Weak Forms MeasureTheory NNReal
open MeasureTheory.Measure (IsHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {ξ η ζ : V →L[ℝ] ℝ} {C : Form V 2 →L[ℝ] ℂ}
    {A : V →ₗ[ℝ] V} {J K : V →L[ℝ] V} {a : G → ℂ}
    {P : L →L[ℝ] L} {b χ : G → ℝ} {x y : G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {B : G ≃ G} {k l : ℝ≥0}

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem inverse (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (ξ : V →L[ℝ] ℝ) (hx : blockAt H.horizontal B x A) :
    pansuAt D B.symm (B x) ∧
      (gradedValue e D (coeff H ξ) B.symm (B x)).comp (block H (pansu e D B x)) = ξ := by
  let f := LinearEquiv.ofBijective A (H.block_equiv hf hi hx).1
  have t := blockAt.symm (a := f) hx hf hi
  constructor
  · obtain ⟨U,lim,_,_⟩ := t
    exact ⟨U,lim,lim.continuous hi.locallyLipschitz⟩
  have a := (compatible hf.locallyLipschitz hx).1
  have b := (compatible hi.locallyLipschitz t).1
  apply ContinuousLinearMap.ext
  intro v
  change ξ ((block H (pansu e D B.symm (B x))).toLinearMap
    ((block H (pansu e D B x)).toLinearMap v)) = ξ v
  rw [a,b]
  exact congrArg ξ (f.symm_apply_apply v)

omit [SecondCountableTopology G] in
theorem sample_limit (φ : Mollifier e μ) (H : Stratified e D i c) (hf : LipschitzWith k B)
    (hi : LipschitzWith l B.symm) (C : Form V 2 →L[ℝ] ℂ) (a : G → ℂ) (χ : G → ℝ)
    (ξ : V →L[ℝ] ℝ) (hx : blockAt H.horizontal B x A) :
    Tendsto (fun r => sample H B C a χ (smoothValue e (coeff H ξ) (φ.mean H B.symm r)) x)
      (𝓝[>] 0) (𝓝 (a x * C (area (diff i e χ x) ξ))) := by
  obtain ⟨p,h⟩ := inverse H hf hi ξ hx
  have t := φ.weighted_limit H (coeff_weight H ξ) le_rfl (coeff_cont H ξ) hi.locallyLipschitz p
  let R := block H (pansu e D B x)
  let f (z : V →L[ℝ] ℝ) := a x * C (area (diff i e χ x) (z.comp R))
  have cf : Continuous f := continuous_const.mul (C.continuous.comp
    (area_cont.comp (continuous_const.prodMk (continuous_id.clm_comp continuous_const))))
  have id : f (gradedValue e D (coeff H ξ) B.symm (B x)) = a x * C (area (diff i e χ x) ξ) :=
    congrArg (fun w => a x * C (area (diff i e χ x) w)) h
  rw [← id]
  exact (cf.tendsto _).comp t

end QINilpotent.PaperII.Relation
