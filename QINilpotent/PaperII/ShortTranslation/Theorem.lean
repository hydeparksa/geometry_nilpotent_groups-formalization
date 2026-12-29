module

public import QINilpotent.PaperII.ShortTranslation.Third
public import QINilpotent.PaperII.ShortSetup.Context

/-! Lemma short:translations. The degree of each conjugate of a translation equals one. At least one such conjugate with bounded first two increments must be non-affine. -/
@[expose] public section
namespace QINilpotent.PaperII.Short
open Module Set
open NNReal Filter Topology MeasureTheory Measure Metric
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff
open Energy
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

structure Witness (H : Stratified e D i c) (vol : Measure G) (U : G ≃ G) : Prop where
  bilip : ∃ K : ℝ≥0, LipschitzWith K U ∧ LipschitzWith K U.symm
  degree : Degree.hasDegree vol e D U 1
  bounded : TwoBound H U
  bad : ¬ gradedAffine D U
  irreducible : irreducibleBlocks H.horizontal vol U

theorem Context.translations (r : Context H vol B) : ∃ U : G ≃ G, Witness H vol U := by
  obtain ⟨K,hf,hi⟩ := r.normal.bilip
  by_contra! deny
  have rigid (y : G) (h : TwoBound H (transfer B y)) : gradedAffine D (transfer B y) := by
    obtain ⟨p,q⟩ := transfer_lip hf hi y
    by_contra bad
    exact deny _ ⟨⟨_,p,q⟩,Degree.shift_degree H vol hf hi y,h,bad,r.rigid p q bad⟩
  have left := vertical H hf hi r.normal.one (identity_limit H r.normal) rigid
  obtain ⟨x,hx⟩ := r.normal.moved
  exact hx (congrFun (id_of_vertical H hf r.normal.one r.first left) x)

end QINilpotent.PaperII.Short
