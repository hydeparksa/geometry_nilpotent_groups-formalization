module

public import QINilpotent.PaperII.RowCriterion.Reconstruct

/-! After processing a set of rows, both their projected coordinates
and their parameters are polynomial on the same positive piece.
Extend the parameter polynomials by zero in the remaining rows. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}
    {G L : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {i : d.row 0 →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [MeasurableSpace G] {μ : Measure G}
    {F : G → G} {g : G → E} {u : G → d.Parameters} {s : Set G}
    {S : Finset d.indices}

structure Problem (d : Loss.System J T W) {i : d.row 0 →ₗ[ℝ] L} (H : Stratified e D i c)
    (μ : Measure G) (F : G → G) (g : G → E) (u : G → d.Parameters) : Prop where
  lip : LocallyLipschitz g
  local_map : LocallyLipschitz F
  nonsingular : Nonsingular e D μ F
  first : ∀ x, proj d 0 (g x) = H.horizontal.p (F x)
  identity : ∀ᵐ x ∂μ, ∀ v, diff e i g x v = d.graph (u x) (H.pansuBlock F x v).val

def Known (d : Loss.System J T W) (e : ExpChart G L) (μ : Measure G) (F : G → G)
    (g : G → E) (u : G → d.Parameters) (s : Set G) (a : d.indices) : Prop :=
  ∃ (P : G → d.row a.val) (Q : G → d.part a.val), IsPoly e P ∧ IsPoly e Q ∧
    ∀ᵐ x ∂μ, x ∈ s → proj d a.val (g x) = P (F x) ∧ u x a = Q (F x)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem partial_parameters (k : ∀ a ∈ S, Known d e μ F g u s a) :
    ∃ Q : G → d.Parameters, IsPoly e Q ∧
      ∀ᵐ x ∂μ, x ∈ s → ∀ a ∈ S, u x a = Q (F x) a := by
  classical
  have t (a : d.indices) : ∃ q : G → d.part a.val, IsPoly e q ∧
      ∀ᵐ x ∂μ, x ∈ s → a ∈ S → u x a = q (F x) := by
    by_cases h : a ∈ S
    · obtain ⟨_,q,_,p,r⟩ := k a h
      exact ⟨q,p,r.mono fun _ z m _ => (z m).2⟩
    exact ⟨_,.const e 0,ae_of_all _ fun _ _ i => (h i).elim⟩
  choose q p r using t
  refine ⟨fun x a => q a x,.pi p,?_⟩
  filter_upwards [ae_all_iff.mpr r] with x z m a n using z a m n

end QINilpotent.PaperII.RowCriterion
