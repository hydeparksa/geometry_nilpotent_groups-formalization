module

public import QINilpotent.PaperII.PlaneRigidity.Compare

/-! Apply the plane law on left cosets in every connected translate. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open GenericFrame OrbitForms WeakMinor GraphLimit
open MeasureTheory.Measure (IsHaarMeasure)

variable {G E : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Dilations G}
    {k l : ℝ≥0} {x y : G}
    {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [IsAddHaarMeasure ν]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G} {T : E →L[ℝ] V}
    [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {A : V →ₗ[ℝ] V}
    {R S W : Submodule ℝ V} {a : V ≃ₗ[ℝ] V}
    {K P : V →L[ℝ] V}
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {F : U → V →L[ℝ] V}

namespace Chart
variable (h : Chart (fullGroup H.horizontal) R W P F)
    (t : Graph.Flat e i R.subtypeL) (m : Submodule.span ℝ (axes (fullGroup H.horizontal) W R) = R)
    (n : finrank ℝ R = finrank ℝ W + 1)
include h t m n

theorem leaves [MeasurableSpace R] [BorelSpace R] (ρ : Measure R) [IsAddHaarMeasure ρ]
    (vol : Measure G) [IsHaarMeasure vol] (hf : LipschitzWith k B) (hi : LipschitzWith l B.symm)
    (s : Preserves H B R) (a : K ∈ MatrixGroup.principal (fullGroup H.horizontal)) :
    ∃ S : Submodule ℝ V, finrank ℝ S = finrank ℝ R ∧
      ∀ᵐ x ∂vol, ∀ᵐ z ∂ρ, plane (Horizon.first H B (K.comp R.subtypeL) x) z = S := by
  let T := K.comp R.subtypeL
  have q := GraphLimit.flat t a
  have u := GraphLimit.inj R a
  obtain ⟨_,r⟩ := Horizon.uniform H hf q
  apply common_plane hf hi q u
  filter_upwards [Graph.sheet_ae (e := e) (i := i) (T := T) (ν := ρ)
    (Energy.full_blocks H vol hf hi)] with x w
  let f := Horizon.first H B T x
  have z : ∀ᵐ y ∂ρ, plane f y ∈ orbit (fullGroup H.horizontal) R := by
    filter_upwards [w,(r x).ae_differentiableAt] with y b p
    obtain ⟨g,l,c⟩ := b
    have e : fderiv ℝ f y = (operator g * K).comp R.subtypeL :=
      ContinuousLinearMap.ext (q.block (J := ContinuousLinearMap.id ℝ V) hf c p)
    rw [plane,e,push_subtype]
    exact GraphLimit.translate l (s _ l _ c) a
  obtain ⟨S,⟨A,b,k⟩,o⟩ := h.constant (closed_full H) (r x) z m n rfl (approximates H hf hi q u x)
  exact ⟨S,by rw [← k,push_finrank (principal_sub _ b)],o⟩

theorem stabilises (v : Normalised H.horizontal vol B) (s : Preserves H B R)
    (a : K ∈ MatrixGroup.principal (fullGroup H.horizontal)) (p : blockAt H.horizontal B x A) :
    ∀ y ∈ push K R, A y ∈ push K R := by
  let : MeasurableSpace R := borel R
  have : BorelSpace R := ⟨rfl⟩
  obtain ⟨_,hf,hi⟩ := v.bilip
  obtain ⟨S,k,z⟩ := h.leaves t m n Measure.addHaar vol hf hi s a
  have e := block_plane hf (GraphLimit.flat t a) z v.attained
  rw [LinearMap.id_comp,push_subtype] at e
  have y := Submodule.eq_of_le_of_finrank_le e (by rw [k,push_finrank (principal_sub _ a)])
  rw [y]
  intro w r
  rw [← y,← push_subtype] at r
  obtain ⟨b,rfl⟩ := r
  exact block_plane hf (GraphLimit.flat t a) z p ⟨b,rfl⟩

end Chart

end QINilpotent.PaperII.PlaneTest
