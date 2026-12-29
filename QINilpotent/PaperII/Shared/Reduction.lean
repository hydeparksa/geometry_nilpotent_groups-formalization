module

public import QINilpotent.PaperII.Shared.LeafMetric

/-! Paper II §2. Entry points for translation comparison and its
application to invariant descent. The two quotients, the contact equations
and the higher-commutator induction have all been discharged. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {A : G →* G} {B : G ≃ G} {K J : ℝ≥0}

open MeasureTheory Measure
variable {R : Triple V Z} {a : V →ₗ[ℝ] V}

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V} {o : G}

namespace Truncation
variable (U : Truncation P R) (M : Grading T D)

include M in
/-- Red:shift for the three coordinate functions of an exponential
chart. The chosen differential is based at o, which may differ from 1. -/
theorem compare (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (gen : generates P) (hc : R.common = ⊥)
    (ha : ∀ᵐ x ∂μ, ∃ d : V →ₗ[ℝ] V, blockAt P B x d ∧ E.map d = E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, R.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ R.restricted E, R.T x y z = 0) ∧
        ∃ d : LeafGauge P E, d.affine (R.restricted E)))
    (hl : limitAt D B o A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (P.lift v) = P.lift (a v)) :
    (∀ x, P.p (B x) - a (P.p x) ∈ R.comparison E) ∧
    ∀ v ∈ T.stage 1, inLie e (P.I E) v → ∀ t : ℝ, ∀ x : G, let b := e.exp (t • v)
      U.third.q (B (x*b)) = U.third.q (B x) * U.third.q (A b) ∧
      U.third.q (B (b*x)) = U.third.q (A b) * U.third.q (B x) ∧
      U.w (A b) (P.p (B x)) = U.w (A b) (a (P.p x)) := by
  apply translation_comparison M U.law hf hi one gen hc ha _ hl graded lift
  refine branch.imp_right ?_
  rintro ⟨ann,d,aff⟩
  exact ⟨ann,d.affine_ambient aff⟩

include M U in
theorem stable (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (hc : R.common = ⊥) (gen : generates P)
    (autos : Set (V ≃ₗ[ℝ] V))
    (symm : ∀ g ∈ autos, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, R.T (g x) (g y) (g z) = k (R.T x y z))
    (ha : ∀ᵐ x ∂μ, ∃ g ∈ autos, blockAt P B x g.toLinearMap)
    (block : blockAt P B o a) (start : errors P B a ≤ E) (inv : invariantUnder autos E) :
    ∃ F, errors P B a ≤ F ∧ F ≤ E ∧ invariantUnder autos F ∧ F ≤ R.comparison (R.restricted F) :=
  stable_comparison M U.law hf hi one hc gen autos symm ha block start inv

end Truncation
end QINilpotent.PaperII
