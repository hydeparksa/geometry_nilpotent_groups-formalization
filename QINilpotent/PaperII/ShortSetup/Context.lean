module

public import QINilpotent.PaperII.ShortSetup.Frame
public import QINilpotent.PaperII.Loss.Conclusion

/-! Paper II §16 begins with the least-rank example in an adapted frame. No irreducibility of the identity component is assumed. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Variation MatrixGroup Orbit Retract Adapted Roots
open QINilpotent.PaperII.Span Strings Diagram Parabolic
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

structure Context (H : Stratified e D i c) (vol : Measure G) (B : G ≃ G) : Prop where
  polar : PolarGroup (fullGroup H.horizontal)
  first : H.tensor.first = ⊥
  third : ∃ x y z, H.tensor.T x y z ≠ 0
  normal : Normalised H.horizontal vol B
  irreducible : irreducibleBlocks H.horizontal vol B
  noncompact : derived (alg (fullGroup H.horizontal)) ⊓ symmetric V ≠ ⊥
  rigid : ∀ {U : G ≃ G} {K J : ℝ≥0}, LipschitzWith K U → LipschitzWith J U.symm →
      ¬ gradedAffine D U → irreducibleBlocks H.horizontal vol U

theorem minimal (M : MinimalCase c) :
    ∃ (b : EuclideanSpace ℝ (Fin (finrank ℝ M.V)) ≃ₗ[ℝ] M.V) (B : M.G ≃ M.G),
      Context (reframe M.H b) M.μ B := by
  obtain ⟨b,p⟩ := mult_metric M.H M.full_irreducible
  let H := reframe M.H b
  have f := frame_first M.H b M.first
  have a : ∃ x y z, H.tensor.T x y z ≠ 0 := by
    obtain ⟨x,y,z,h⟩ := M.third
    obtain ⟨x,rfl⟩ := b.surjective x
    obtain ⟨y,rfl⟩ := b.surjective y
    obtain ⟨z,rfl⟩ := b.surjective z
    exact ⟨x,y,z,h⟩
  have ng : ¬ globalAffinity M.D := by
    obtain ⟨_,hf,hi⟩ := M.normal.bilip
    exact fun h => not_affine M.H M.normal (h _ _ _ hf hi)
  obtain ⟨B,h⟩ := H.exists_normalised M.μ (mt H.global_iff.mpr ng)
  have irr {U : M.G ≃ M.G} {K J : ℝ≥0} (f : LipschitzWith K U)
      (g : LipschitzWith J U.symm) (bad : ¬ gradedAffine M.D U) :=
    transport_irreducible M.H b (irreducible_any M.H M.μ M.lower M.first f g bad)
  obtain ⟨_,hf,hi⟩ := h.bilip
  have j := irr hf hi (not_affine H h)
  exact ⟨b,B,p,f,a,h,j,Pairs.red_compact p f a h j,irr⟩

theorem Context.data (r : Context H vol B) :
    ∃ (T : Submodule ℝ (V →L[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ),
      Generated (fullGroup H.horizontal) Y μ ∧ TopWeight Y μ ∧ Separates Y (hWeights T) := by
  have : Nontrivial V := by
    obtain ⟨x,y,z,h⟩ := r.third
    exact ⟨x,0,fun t => h (by rw [t]; simp)⟩
  obtain ⟨T,t⟩ := torus_exists (fullGroup H.horizontal)
  obtain ⟨Y,h,s⟩ := t.generic (closed_full H) Set.finite_empty
  rw [Set.union_empty] at s
  obtain ⟨μ,u⟩ := top_exists t.toCommuting Y
  exact ⟨T,Y,μ,Loss.generated r.polar r.first r.third r.normal r.irreducible t h s u,u,s⟩

end QINilpotent.PaperII.Short
