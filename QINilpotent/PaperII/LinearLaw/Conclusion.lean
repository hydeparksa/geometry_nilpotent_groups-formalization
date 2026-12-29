module

public import QINilpotent.PaperII.LinearLaw.Rigidity
public import QINilpotent.PaperII.Reduction.Minimal

/-! Paper II §11, mult:projection, in the reduced case. Conditions on
one distinguished orbit suffice, since the identity block is attained. -/
@[expose] public section
namespace QINilpotent.PaperII.LinearLaw
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open FiniteType Projected

variable {G : Type*} [Group G] [MetricSpace G] {D : Dilations G}
    {k l : ℝ≥0} {x y : G} {r : ℝ}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ}
    {J : Subgroup (V ≃ₗ[ℝ] V)} {d : ℕ}
    {α : Form V d}
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsIsometricSMul G G]
    [FiniteDimensional ℝ L] {H : Stratified e D i c} {B : G ≃ G}
variable {A : V →ₗ[ℝ] V}
variable [MeasurableSpace G] [BorelSpace G] {vol : Measure G} [IsHaarMeasure vol]
    [SecondCountableTopology G] {ι : Type*} {P : ι → Submodule ℝ V}
    {R S : Submodule ℝ V} {a : V ≃ₗ[ℝ] V}
variable {X : Submodule ℝ (R →L[ℝ] S)} {b : Basis (Fin (d+1)) ℝ R}
    {K : V →L[ℝ] V} {U : R →L[ℝ] S}

open MatrixGroup GraphLimit OrbitForms Reduction

theorem of_preserves (r : Reduced H vol B) (t : Graph.Flat e i R.subtypeL)
    (m : Preserves H B R) (z : R ≤ Sᗮ) (s : S ≠ ⊥)
    (g : Charts (fullGroup H.horizontal) X) (w : ∀ i, GraphLabel.Kernel X (b i)) : False := by
  apply impossible r.normal (GraphLimit.no_rank r.simple (closed_full H) z s (b 0) (b.ne_zero _))
  exact fun _ _ _ a => mult_linear r.normal r.polar t m g w a

theorem mult_projection [Countable ι] (r : Reduced H vol B)
    (t : Graph.Flat e i R.subtypeL) (n : 2 ≤ finrank ℝ R)
    (p : Separated (finrank ℝ R) (fullGroup H.horizontal) P)
    (q : Cover (fullGroup H.horizontal) R P)
    (z : R ≤ Sᗮ) (s : S ≠ ⊥) (g : Charts (fullGroup H.horizontal) X)
    (w : ∀ i, GraphLabel.Kernel X (b i)) : False :=
  of_preserves r t (GraphLimit.preserves r.normal r.polar t n p q) z s g w

end QINilpotent.PaperII.LinearLaw
