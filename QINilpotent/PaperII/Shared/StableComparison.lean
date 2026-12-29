module

public import QINilpotent.PaperII.Shared.BracketComparison
public import QINilpotent.PaperII.Shared.Descent

/-! Paper II §2, red:minimal. The shift premise in stable_space is now
a consequence of the comparison theorem on every invariant zero-triple
subspace. The given family contains the differential blocks almost
everywhere. It need not already be closed under multiplication. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z Q H : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    [Group Q] [Group H] [TopologicalSpace H]
    {S : SecondLayer P Q Z} {C : ThirdLayer S H}
    {A : G →* G} {B : G ≃ G} {u : G} {b : ℝ → G} {j : ℕ} {K J : ℝ≥0}

open MeasureTheory Measure
variable {R : Triple V Z} {a : V →ₗ[ℝ] V}

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [IsTopologicalGroup H] [T2Space H]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V} {o : G}

/-- The displacement span measured relative to the chosen block. -/
def errors (P : Horizontal e D V) (B : G ≃ G) (a : V →ₗ[ℝ] V) :=
  Submodule.span ℝ (Set.range (fun x => P.p (B x) - a (P.p x)))

theorem stable_comparison (M : Grading T D) (law : productLaw C R)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (hc : R.common = ⊥) (gen : generates P)
    (autos : Set (V ≃ₗ[ℝ] V))
    (symm : ∀ g ∈ autos, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, R.T (g x) (g y) (g z) = k (R.T x y z))
    (ha : ∀ᵐ x ∂μ, ∃ g ∈ autos, blockAt P B x g.toLinearMap)
    (block : blockAt P B o a) (start : errors P B a ≤ E) (inv : invariantUnder autos E) :
    ∃ U, errors P B a ≤ U ∧ U ≤ E ∧ invariantUnder autos U ∧ U ≤ R.comparison (R.restricted U) := by
  apply stable_space R autos symm _ E start inv
  intro F hF hzero
  have data : ComparisonData C μ R F B := by
    refine ⟨one,?_,hc,gen,law,Or.inl ?_⟩
    · apply ha.mono
      rintro x ⟨g,hg,hb⟩
      exact ⟨_,hb,hF g hg⟩
    · intro v hv x hx y hy
      have m : v ∈ R.restricted F := hzero.symm ▸ hv
      exact m.2 x hx y hy
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact data.comparison M hf hi block x

end QINilpotent.PaperII
