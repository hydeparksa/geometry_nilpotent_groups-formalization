module

public import QINilpotent.PaperII.Shared.PolynomialRays
public import QINilpotent.PaperII.Shared.Characters
public import QINilpotent.PaperII.Shared.LeafQuotient

/-! Paper II §2, red:minimal. Reduction to lower-rank affinity and the
polynomial criterion. The latter is proved in Weak.Criterion. -/
@[expose] public section
namespace QINilpotent.PaperII
open MeasureTheory Measure NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {B : G ≃ G} {K J : ℝ≥0} {R : Triple V Z}

/-- The application of red:module to the contact system. The other coordinates
need only be continuous. The displacement is Lipschitz. -/
def polynomialCriterion (P : Horizontal e D V) (R : Triple V Z) : Prop :=
  noCharacters R → ∀ (u : G → V) (w : G → V →ₗ[ℝ] Z) (z : G → Z),
    (∃ k, LipschitzWith k u) → (∀ v, Continuous (fun x => w x v)) → Continuous z →
    HorizontalSystem P R u w z → polynomialRays D u

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V}

namespace Truncation
variable (U : Truncation P R) (M : Grading T D)

include U M in
theorem irreducible_of_criterion (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (hs : R.first = ⊥) (gen : generates P) (lower : lowerQuotients P R)
    (criterion : polynomialCriterion P R)
    (ha : ∀ᵐ x ∂μ, ∃ g : V ≃ₗ[ℝ] V, blockAt P B x g.toLinearMap ∧ E.map g.toLinearMap = E ∧
       ∃ k : Z ≃ₗ[ℝ] Z, ∀ u v w, R.T (g u) (g v) (g w) = k (R.T u v w))
    (id : blockAt P B 1 LinearMap.id) (nontrivial : ∃ x, B x ≠ x) :
    E = ⊥ ∨ E = ⊤ := by
  by_contra! h
  have sys := U.linear_system M hf hi one hs gen lower.leaves ha id h.1 h.2
  obtain ⟨_,lip⟩ := P.proj_lip
  have cont : Continuous (fun x => x⁻¹ * B x) := continuous_id.inv.mul hf.continuous
  have poly := criterion (noCharacters_of_first hs) _ _ _ ⟨_,(lip.comp hf).sub lip⟩
    (fun v => (U.cw.comp cont).clm_apply continuous_const) (U.cz.comp cont) sys
  have blocks : ∀ᵐ x ∂μ, ∃ a, blockAt P B x a := by
    apply ha.mono
    rintro x ⟨g,b,_⟩
    exact ⟨_,b⟩
  obtain ⟨x,hx⟩ := nontrivial
  exact hx (identity_of_polynomial T hf hi one gen blocks id poly x)

end Truncation
end QINilpotent.PaperII
