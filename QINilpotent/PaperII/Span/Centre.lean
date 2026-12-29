module

public import QINilpotent.PaperII.Span.Irreducible
public import QINilpotent.PaperII.Centre.Lines

/-! Each summand lies in one joint weight space for the
symmetric centre. The existence of a non-zero lowering already
rules out the alternative of weight lines. -/
@[expose] public section
namespace QINilpotent.PaperII.Span
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots Orbit Retract
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    {E F W : Submodule ℝ V} {T : Submodule ℝ (V →L[ℝ] V)}
    {Y Z : T} {μ ν α β : T →ₗ[ℝ] ℝ} {S R : Set (T →ₗ[ℝ] ℝ)}
    {x y : V} {X : V →L[ℝ] V} {r : ℝ} {M : Subgroup (V ≃ₗ[ℝ] V)}
open MeasureTheory Measure
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G] {B : G ≃ G}

theorem Family.in_central_space (f : Family M Y μ S) {U : Submodule ℝ (V →L[ℝ] V)}
    (z : Centre.SymmetricCentre M U) :
    ∃ γ ∈ hWeights U, cyclic M (hSpace T μ) ≤ hSpace U γ := by
  have sub : U ≤ T := z.eq.le.trans (f.torus.central f.closed f.polar)
  let γ := μ.comp (Submodule.inclusion sub)
  have incl : hSpace T μ ≤ hSpace U γ := by
    intro x hx
    exact mem_hSpace.mpr fun X => mem_hSpace.mp hx (Submodule.inclusion sub X)
  obtain ⟨x,hx,nx⟩ := mem_weights.mp f.top.occurs
  refine ⟨γ,mem_weights.mpr ⟨x,incl hx,nx⟩,cyclic_le fun A a y hy => ?_⟩
  have k : alg M ≤ preserving (hSpace U γ) := fun _ h => preserves_neutral (z.neutral h)
  exact preserves_principal f.closed k a y (incl hy)

theorem Family.scalar (f : Family (fullGroup H.horizontal) Y μ S)
    (n : Normalised H.horizontal vol B) (irr : irreducibleBlocks H.horizontal vol B) :
    ScalarCentre (fullGroup H.horizontal) := by
  have z : Centre.SymmetricCentre (fullGroup H.horizontal)
      (centre (alg (fullGroup H.horizontal)) ⊓ symmetric V) := ⟨f.closed,f.polar,rfl⟩
  rcases z.scalar_or_lines n irr with a|⟨_,b⟩
  · exact a
  obtain ⟨γ,m,h⟩ := f.in_central_space z
  have d := (f.large f.first).trans (Submodule.finrank_mono h)
  rw [b γ m] at d
  omega

end QINilpotent.PaperII.Span
