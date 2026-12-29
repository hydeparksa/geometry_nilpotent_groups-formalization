module

public import QINilpotent.PaperI.EstimateMonic.Criterion
public import QINilpotent.PaperI.EstimateCharacter.Powers

/-! Paper I §3, le:monic. The original system and the pure powers have
a common estimate type and height. The operator identities depend
only on the formal system. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

open FiniteType ComplexPair

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} [IsTopologicalGroup G]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    {ν : Measure L} [IsAddHaarMeasure ν]
    {P : (ℕ → Ω → ℝ) → Prop} (H : Stratified e δ i c) (C : Costs P)
    {ι κ : Type*} [Finite ι] [Finite κ] (v : Basis ι ℝ V)
    {a : ι → ℕ} {b : κ → ℕ} {S : Set (Row ι κ)} {J : Set ι}
    {d : ℕ} {r : Row ι κ}
    {f : κ → ComplexPair (Family e μ)}

/-- The differential system may be underdetermined at characters that
do not vanish on the distinguished letters J. -/
theorem monic (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : Restricted J S) (hr : (grading a b).pure d r)
    (h : ∀ R ∈ S, evaluate (operators μ H v) f R ∈ complexHigh e μ ν C)
    (powers : ∀ j ∈ J, ∃ k : ℕ, (operators μ H v j ^ k)
      (evaluate (operators μ H v) f r) ∈ complexHigh e μ ν C) :
    evaluate (operators μ H v) f r ∈ complexHigh e μ ν C :=
  eliminate ha hom test hr (operators_step H μ v (n := c) (by omega))
    (high_stable H C v) (high_saturated H C v) h powers

/-- A real row is often defined in the application by an explicit
combination of weak derivatives. It suffices to identify it once. -/
theorem monic_real {u : Family e μ} (ha : ∀ j, 0 < a j) (hom : Graded a b S)
    (test : Restricted J S) (hr : (grading a b).pure d r)
    (h : ∀ R ∈ S, evaluate (operators μ H v) f R ∈ complexHigh e μ ν C)
    (eq : evaluate (operators μ H v) f r = ofReal u)
    (powers : ∀ j ∈ J, ∃ k : ℕ, High P ν ((D (stratifiedLaw H) (i (v j)) ^ k) u)) :
    High P ν u := by
  apply (real_high_iff C).mp
  rw [← eq]
  apply monic H C v ha hom test hr h
  intro j hj
  obtain ⟨k,hk⟩ := powers j hj
  exact ⟨k,by rw [eq,operator_power]; exact (real_high_iff C).mpr hk⟩

end QINilpotent.PaperI.Estimates
