module

public import QINilpotent.PaperII.LinearLaw.System

/-! The finite-type criterion for a normalised map. The global Lipschitz
bound turns the vanishing of long words into constant increments. -/
@[expose] public section
namespace QINilpotent.PaperII.LinearLaw
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open FiniteType Projected

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {B : G ≃ G} {k l : ℝ≥0} {v : V} {ξ : V →ₗ[ℝ] ℝ}
    {N : Submodule ℝ (V →ₗ[ℝ] V)}
    {ι : Type*} [Fintype ι] {b : Basis ι ℝ V}

theorem rays (hf : LipschitzWith k F) (n : Moments.NoRankOne N.subtype)
    (t : ∀ᵐ x ∂μ, (Energy.gradient H F x).toLinearMap ∈ N) :
    polynomialRays D (H.offset F) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  let b := Module.finBasis ℝ V
  obtain ⟨m,hm⟩ := finite_type b hf.locallyLipschitz n t
  obtain ⟨C,u⟩ := H.horizontal.proj_lip
  have l : LipschitzWith (C*k+C) (H.offset F) := (u.comp hf).sub u
  apply rays_of_increments H.generates l.continuous
  intro v x
  apply b.ext_elem
  intro a
  rw [← Basis.coord_apply,← Basis.coord_apply,map_sub,map_sub]
  exact constant_increment (f := coordinates l.continuous (b.coord a))
    H.generates ((b.coord a).toContinuousLinearMap.lipschitzWith.comp l) (hm a) v x

theorem impossible (p : Normalised H.horizontal μ B) (n : Moments.NoRankOne N.subtype)
    (t : ∀ a ∈ fullGroup H.horizontal, ∀ x, blockAt H.horizontal B x a.toLinearMap →
      a.toLinearMap ∈ N) : False := by
  obtain ⟨_,hf,hi⟩ := p.bilip
  have hb := Energy.full_blocks H μ hf hi
  have w : ∀ᵐ x ∂μ, (Energy.gradient H B x).toLinearMap ∈ N := by
    filter_upwards [hb] with x m
    obtain ⟨a,r,z⟩ := m
    rw [Energy.gradient,Variation.block_operator H hf z]
    exact N.sub_mem (t a r x z) (t 1 (Subgroup.one_mem _) 1 p.attained)
  obtain ⟨x,u⟩ := p.moved
  refine u (identity_of_polynomial H.triangular hf hi p.one H.generates
    (μ := μ) ?_ p.attained (rays hf n w) x)
  filter_upwards [hb] with y h
  obtain ⟨a,_,s⟩ := h
  exact ⟨_,s⟩

end QINilpotent.PaperII.LinearLaw
