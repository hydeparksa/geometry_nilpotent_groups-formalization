module

public import QINilpotent.PaperII.Shared.Reduction

/-! Paper II §2, red:minimal. Start with any nonzero proper invariant E.
If D_E is nonzero it already has zero internal triple. Otherwise E itself
has zero first kernel. This avoids a separate minimal choice of E. -/
@[expose] public section
namespace QINilpotent.PaperII
open Filter Topology NNReal

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {B : G ≃ G} {K J : ℝ≥0}

open MeasureTheory Measure
variable {R : Triple V Z} {a : V →ₗ[ℝ] V}

theorem comparison_invariant (R : Triple V Z) (A : Set (V ≃ₗ[ℝ] V))
    (autos : ∀ g ∈ A, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, R.T (g x) (g y) (g z) = k (R.T x y z))
    {E : Submodule ℝ V} (inv : invariantUnder A E) : invariantUnder A (R.comparison E) := by
  intro g hg
  obtain ⟨k,hk⟩ := autos g hg
  ext x
  obtain ⟨x,rfl⟩ := g.surjective x
  have eq := R.comparison_iff g k hk E x
  rw [inv g hg] at eq
  rw [eq]
  exact map_member

theorem internal_zero {E : Submodule ℝ V} (h : R.restricted E = E) :
    ∀ a ∈ E, ∀ x ∈ E, ∀ y ∈ E, R.T a x y = 0 := by
  intro a ha
  have m : a ∈ R.restricted E := h.symm ▸ ha
  exact m.2

variable [IsIsometricSMul G G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {T : Triangular e} {E : Submodule ℝ V} {o : G}

/-- The precise application of minimality still required on lower-rank
leaves and their quotients. -/
def smallerLeaves (P : Horizontal e D V) (R : Triple V Z) : Prop :=
  ∀ F : Submodule ℝ V, F ≠ ⊤ → R.restricted F ≠ F → F ≤ R.comparison (R.restricted F) →
    affineLeaf P F (R.restricted F)

namespace Truncation
variable (U : Truncation P R) (M : Grading T D)

include U M in
theorem reduce_invariant (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (one : B 1 = 1) (hs : R.first = ⊥) (gen : generates P) (lower : smallerLeaves P R)
    (autos : Set (V ≃ₗ[ℝ] V))
    (symm : ∀ g ∈ autos, ∃ k : Z ≃ₗ[ℝ] Z, ∀ x y z, R.T (g x) (g y) (g z) = k (R.T x y z))
    (ha : ∀ᵐ x ∂μ, ∃ g ∈ autos, blockAt P B x g.toLinearMap)
    (block : blockAt P B o a) (inv : invariantUnder autos E) (ne : E ≠ ⊥) (proper : E ≠ ⊤) :
    errors P B a ≤ R.comparison (errors P B a) := by
  have hc : R.common = ⊥ := bot_unique (hs ▸ R.common_le_first)
  have comparison (F : Submodule ℝ V) (hF : invariantUnder autos F)
      (br : (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, R.T x y z = 0) ∨
        ((∀ x ∈ F, ∀ y, ∀ z ∈ R.restricted F, R.T x y z = 0) ∧
          affineLeaf P F (R.restricted F))) : errors P B a ≤ R.comparison F := by
    have data : ComparisonData U.third μ R F B := by
      refine ⟨one,?_,hc,gen,U.law,br⟩
      apply ha.mono
      rintro x ⟨g,hg,hb⟩
      exact ⟨_,hb,hF g hg⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact data.comparison M hf hi block x
  have stable (F : Submodule ℝ V) (hp : F ≠ ⊤) (iv : invariantUnder autos F)
      (st : F ≤ R.comparison (R.restricted F)) : errors P B a ≤ R.comparison F := by
    apply comparison F iv
    by_cases h : R.restricted F = F
    · exact Or.inl (internal_zero h)
    · exact Or.inr ⟨fun _ hx => st hx,lower F hp h st⟩
  have start : ∃ W, W ≠ ⊥ ∧ invariantUnder autos W ∧ errors P B a ≤ R.comparison W := by
    by_cases hd : R.restricted E = ⊥
    · refine ⟨E,ne,inv,stable E proper inv ?_⟩
      rw [hd]
      intro x _ y z hz
      have zero : z = 0 := hz
      rw [zero,map_zero]
    · have hD := invariant_restricted R autos symm inv
      refine ⟨_,hd,hD,comparison _ hD (Or.inl ?_)⟩
      exact fun _ hx _ hy _ hz => hx.2 _ hy.1 _ hz.1
  obtain ⟨W,hw,iw,le⟩ := start
  have ip := comparison_invariant R autos symm iw
  obtain ⟨F,ef,fp,fi,fs⟩ := U.stable M hf hi one hc gen autos symm ha block le ip
  have hp : F ≠ ⊤ := fun ht => proper_comparison R hs hw (top_unique (ht ▸ fp))
  exact (stable F hp fi fs).trans (R.comparison_antitone ef)

end Truncation
end QINilpotent.PaperII
