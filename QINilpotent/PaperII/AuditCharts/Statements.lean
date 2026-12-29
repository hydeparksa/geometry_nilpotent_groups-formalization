module

public import QINilpotent.PaperII.AuditCharts.Grading
public import QINilpotent.PaperII.AuditMetric.Leaf
public import QINilpotent.PaperII.Statements.Energy

/-! Paper II §§1–2. The principal statements in terms of horizontal length, including the intrinsic leaf metric. The affinity equivalence applies independently to either proof. -/
@[expose] public section
namespace QINilpotent.PaperII.Audit
open Module MeasureTheory Measure Filter Topology Set Metric NNReal Weak
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
    (H : Stratified e D i c) [IsIsometricSMul G G]

def global (e : ExpChart G L) (i : V →ₗ[ℝ] L) : Prop :=
  ∀ F : G → G, bilipschitz e i F → chartAffine e i F

include H

theorem global_iff : global e i ↔ globalAffinity D := by
  constructor
  · intro h B K J f g
    exact from_chart H (h B (bilipschitz_of_inverse H f g))
  intro h F b
  obtain ⟨B,K,J,rfl,f,g⟩ := equivalence H b
  exact to_chart H (h B K J f g)

open Variation

theorem energy (hs : H.tensor.first = ⊥)
    (test : ∀ᶠ m : ℝ in atTop, ∃ P : (L →L[ℝ] L) → ℝ, Cartan.HomologyTest e D P ∧
      P 1 = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ a ∈ fullGroup H.horizontal, InBounds m a →
        ∀ A, Realises H a A → 0 < A.det → c * ‖operator a - 1‖^2 ≤ P A) :
    global e i :=
  (global_iff H).mpr (Statements.intro_energy H hs test)

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    {F : G → G} {E : Submodule ℝ V} {a : V →ₗ[ℝ] V} {o : G}

theorem translation (h : bilipschitz e i F) (one : F 1 = 1) (hc : H.tensor.common = ⊥)
    (inv : ∀ᵐ x ∂μ, ∀ b, blockAt H.horizontal F x b → E.map b ≤ E)
    (branch : (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, H.tensor.T x y z = 0) ∨
      ((∀ x ∈ E, ∀ y, ∀ z ∈ H.tensor.restricted E, H.tensor.T x y z = 0) ∧
        intrinsicLeaf H E))
    (ha : blockAt H.horizontal F o a) :
    ∀ x, H.horizontal.p (F x) - a (H.horizontal.p x) ∈ H.tensor.comparison E := by
  obtain ⟨B,K,J,rfl,f,g⟩ := equivalence H h
  refine Statements.intro_translation H (μ := μ) f g one hc ?_
    (branch.imp id (And.imp id (leaf_affine H E))) ha
  filter_upwards [inv] with x hx b m
  have j := (H.block_equiv f g m).1.1
  apply Submodule.eq_of_le_of_finrank_le (hx b m)
  exact (E.equivMapOfInjective b j).finrank_eq.le

end QINilpotent.PaperII.Audit
