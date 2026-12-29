module

public import QINilpotent.PaperII.Graph.Test

/-! Project the horizontal block, weight its image line and
evaluate on a covector. At the zero vector this vanishes for
every choice of the weight at the zero subspace. -/
@[expose] public section
namespace QINilpotent.PaperII.Graph
open Module Filter Topology Set Metric MeasureTheory NNReal Weak Forms Assignment QINilpotent.PaperII.Relation Leaf
open MeasureTheory.Measure (IsAddHaarMeasure IsHaarMeasure IsMulRightInvariant)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    {v w u : V} {J : V →L[ℝ] V} {x : G} {ξ η : V →L[ℝ] ℝ}
    {B : G ≃ G} {k l : ℝ≥0} {A : V →ₗ[ℝ] V}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [IsHaarMeasure μ] [SecondCountableTopology G]
    {Φ : Submodule ℝ V → ℝ}

noncomputable def probe (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (v : V) :=
  Φ (Submodule.span ℝ ({v} : Set V)) * η v

noncomputable def reading (H : Stratified e D i c) (B : G ≃ G) (J : V →L[ℝ] V)
    (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (v : V) (x : G) :=
  probe Φ η (J (H.pansuBlock B x v))

omit [FiniteDimensional ℝ V] in
theorem probe_zero (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) : probe Φ η 0 = 0 := by
  rw [probe,map_zero,mul_zero]

omit [FiniteDimensional ℝ V] in
theorem measurable_probe [MeasurableSpace V] [BorelSpace V] (h : Weight 1 Φ) (η : V →L[ℝ] ℝ) :
    Measurable (probe Φ η) := by
  have t : Measurable (fun v : V => fun _ : Fin 1 => v) :=
    Measurable.of_eval fun _ => measurable_id
  unfold probe
  simpa only [Function.comp_def,range_const] using! (h.borel.comp t).mul η.continuous.measurable

theorem reading_local [MeasurableSpace V] [BorelSpace V] (H : Stratified e D i c)
    (hf : LipschitzWith k B) (J : V →L[ℝ] V) (h : Weight 1 Φ)
    (η : V →L[ℝ] ℝ) (v : V) : LocalField μ (reading H B J Φ η v) := by
  let f (P : L →L[ℝ] L) := J (block H P v)
  have t : Continuous f := by unfold f block; fun_prop
  have u := (H.pansu_field μ hf.locallyLipschitz).postcomp t
  refine ⟨((measurable_probe h η).comp_aemeasurable u.measurable.aemeasurable).aestronglyMeasurable,
    fun s hs => ?_⟩
  obtain ⟨M,b⟩ := h.bounded
  obtain ⟨N,r⟩ := (u.postcomp η.continuous).bound s hs
  refine ⟨M*N,fun x hx => ?_⟩
  rw [reading,probe,norm_mul]
  exact mul_le_mul (b _) (r x hx) (norm_nonneg _) ((norm_nonneg _).trans (b ⊥))

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [LocallyCompactSpace G] in
theorem reading_eq (hf : LipschitzWith k B) (m : blockAt H.horizontal B x A)
    (J : V →L[ℝ] V) (Φ : Submodule ℝ V → ℝ) (η : V →L[ℝ] ℝ) (v : V) :
    reading H B J Φ η v x = probe Φ η (J (A v)) := by
  rw [reading]
  exact congrArg (fun M : V →ₗ[ℝ] V => probe Φ η (J (M v)))
    (compatible hf.locallyLipschitz m).1

end QINilpotent.PaperII.Graph
