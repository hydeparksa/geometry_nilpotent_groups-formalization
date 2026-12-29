module

public import QINilpotent.PaperII.DerivedSplit.Weights

/-! Paper II §12, mult:simple. The derived algebra is split semisimple or the positive system is a single reduced root of multiplicity greater than one. -/
@[expose] public section
namespace QINilpotent.PaperII.DerivedSplit
open Module Filter Topology Set Metric Variation Adapted MatrixGroup Roots
open scoped RealInnerProductSpace InnerProduct ContDiff
open QINilpotent.PaperII.Span Strings Orbit Diagram Retract Parabolic Chart
open Forms Homology Representation Stratified Coercivity Neutral
open DoubleWall Edge SimpleRoots
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open NNReal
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
    {a : V ≃ₗ[ℝ] V} {k l : ℝ≥0}

structure Split (g : Generated M Y μ) : Prop where
  lines : SimpleRoots.Lines M Y
  semisimple : LieAlgebra.IsSemisimple ℝ (algebra g.closed)
  cartan : (torus g.toChamber).IsCartanSubalgebra
  diagonal : ∀ H : torus g.toChamber,
    (⨆ r : ℝ, (LieModule.toEnd ℝ (torus g.toChamber) (algebra g.closed) H).eigenspace r) = ⊤
  centraliser : rootSpace M T 0 = T
  centre : ScalarCentre M
  highest : hSpace (subtorus M T) (restrictWeight M μ) = hSpace T μ

theorem split_of_lines (g : Generated M Y μ) (k : finrank ℝ (hSpace T μ) = 1)
    (l : SimpleRoots.Lines M Y) : DerivedSplit.Split g :=
  ⟨l,algebra_semisimple g.closed g.polar,cartan g.toChamber (neutral_eq g k l),
    diagonal g.toChamber,neutral_eq g k l,scalar g,same_weight g g.highest.occurs⟩

theorem mult_simple (r : Reduction.Reduced H vol B)
    (g : Generated (fullGroup H.horizontal) Y μ) (u : TopWeight Y μ)
    (s : Separates Y (hWeights T)) :
    DerivedSplit.Split g ∨ ∃ α, Single (fullGroup H.horizontal) Y α :=
  (alternative r g u s).imp_left (split_of_lines g (Quarter.mult_multiple r g u s))

theorem from_reduction (r : Reduction.Reduced H vol B) :
    ∃ (T : Submodule ℝ (V →L[ℝ] V)) (Y : T) (μ : T →ₗ[ℝ] ℝ)
      (g : Generated (fullGroup H.horizontal) Y μ),
      TopWeight Y μ ∧ Separates Y (hWeights T) ∧ finrank ℝ (hSpace T μ) = 1 ∧
        (DerivedSplit.Split g ∨ ∃ α, Single (fullGroup H.horizontal) Y α) := by
  have : Nontrivial V := by
    obtain ⟨x,y,z,h⟩ := r.third
    exact ⟨x,0,fun t => h (by rw [t]; simp)⟩
  obtain ⟨T,t⟩ := torus_exists (fullGroup H.horizontal)
  obtain ⟨Y,h,s⟩ := t.generic (closed_full H) Set.finite_empty
  rw [Set.union_empty] at s
  obtain ⟨μ,u⟩ := top_exists t.toCommuting Y
  have g := Loss.generated r.polar r.first r.third r.normal r.irreducible t h s u
  exact ⟨T,Y,μ,g,u,s,Quarter.mult_multiple r g u s,mult_simple r g u s⟩

end QINilpotent.PaperII.DerivedSplit
