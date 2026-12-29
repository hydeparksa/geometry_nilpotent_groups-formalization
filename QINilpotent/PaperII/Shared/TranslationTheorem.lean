module

public import QINilpotent.PaperII.Shared.StableComparison

/-! Paper II §2, red:shift. The conclusion holds on the whole vertical
part of the Lie algebra of I_E, including sums of different degrees.
The differential may be taken at any point. -/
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

variable [IsIsometricSMul G G] [IsTopologicalGroup G] {T : Triangular e} {E : Submodule ℝ V}

theorem Grading.vertical_image (M : Grading T D)
    (ca : Continuous A) (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    {v : L} (hv : v ∈ T.stage 1) (iv : inLie e (P.I E) v) (t : ℝ) :
    P.p (A (e.exp (t • v))) = 0 := by
  let N := (P.preimage ⊥).comap A
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have ci : IsClosed (P.I E : Set G) := (Subgroup.normalClosure _).isClosed_topologicalClosure
  have cn : IsClosed (N : Set G) := (isClosed_singleton (x := (0 : V))).preimage (P.cont.comp ca)
  have incl : inLie e N v := by
    refine M.induction ci cn (P.scale_I E) ?_ le_rfl hv iv
    intro i hi y _ hy _ _ s
    exact (M.line hy).vertical (P := P) (Nat.succ_le_succ hi) ca graded s
  exact incl t

variable [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {μ : Measure G}
    [IsHaarMeasure μ] [IsTopologicalGroup H] [T2Space H]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
    {o : G}

namespace ComparisonData

theorem bracket (data : ComparisonData C μ R E B) (M : Grading T D)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (hl : limitAt D B o A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    {v : L} (hv : v ∈ T.stage 1) (iv : inLie e (P.I E) v) (t : ℝ) (x : G) :
    S.read (A (e.exp (t • v))) (P.p (B x)) = S.read (A (e.exp (t • v))) (P.p (A x)) := by
  have : (P.I E).Normal := (Subgroup.normalClosure _).is_normal_topologicalClosure
  have core : e.exp (t • v) ∈ (identified C B A).normalCore := by
    intro g
    obtain ⟨y,rfl⟩ := e.exp.surjective g
    rw [T.conj,map_smul]
    exact data.directions hf hi hl graded M 1 le_rfl _ (M.ad_mem y hv) (iv.ad T y) t
  exact identified.bracket core (M.vertical_image (hl.lip hf).continuous graded hv iv t) x

end ComparisonData

/-- Translation comparison. The map q is the projection retaining the
first three coordinates with the central part of layer two removed. -/
theorem translation_comparison (M : Grading T D) (product : productLaw C R)
    (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) (one : B 1 = 1)
    (gen : generates P) (hc : R.common = ⊥)
    (ha : ∀ᵐ x ∂μ, ∃ d : V →ₗ[ℝ] V, blockAt P B x d ∧ E.map d = E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, R.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ R.restricted E, R.T x y z = 0) ∧ affineLeaf P E (R.restricted E)))
    (hl : limitAt D B o A)
    (graded : ∀ r : ℝ, 0 < r → ∀ u, A (D.δ r u) = D.δ r (A u))
    (lift : ∀ v, A (P.lift v) = P.lift (a v)) :
    (∀ x, P.p (B x) - a (P.p x) ∈ R.comparison E) ∧
    ∀ v ∈ T.stage 1, inLie e (P.I E) v → ∀ t : ℝ, ∀ x : G, let b := e.exp (t • v)
      C.q (B (x*b)) = C.q (B x) * C.q (A b) ∧
      C.q (B (b*x)) = C.q (A b) * C.q (B x) ∧
      S.read (A b) (P.p (B x)) = S.read (A b) (a (P.p x)) := by
  have data : ComparisonData C μ R E B := ⟨one,ha,hc,gen,product,branch⟩
  refine ⟨data.comparison M hf hi (o := o) ⟨A,hl,graded,lift⟩,?_⟩
  intro v hv iv t x
  obtain ⟨right,left⟩ := data.shifts hf hi hl graded M hv iv t x
  exact ⟨right,left,by rw [← gen.project lift]; exact data.bracket M hf hi hl graded hv iv t x⟩

end QINilpotent.PaperII
