module

public import QINilpotent.PaperII.RowCriterion.Induction

/-! The top coordinate is prescribed on the whole group. Adding the
polynomial lower rows gives a single branch on a positive set. -/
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
    [BorelSpace G] [IsHaarMeasure μ] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem Problem.branch (h : Problem d H μ F g u)
    (p : ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d H μ a) :
    ∃ (s : Set G) (P : G → E), Law H μ F s ∧ 0 < μ s ∧ IsPoly e P ∧
      (∀ y, proj d 0 (P y) = H.horizontal.p y) ∧ ∀ᵐ x ∂μ, x ∈ s → g x = P (F x) := by
  obtain ⟨s,w,o,k⟩ := h.all p
  choose q _ b _ r using k
  let P (y : G) := (H.horizontal.p y).val + ∑ a : d.indices, (q a y).val
  have t : IsPoly e H.horizontal.p := by
    unfold IsPoly
    simp only [Function.comp_def,H.horizontal_exp]
    exact PolynomialMap.linear H.first
  refine ⟨s,P,w,o,(t.map (d.row 0).subtype).add
    (.sum _ fun a _ => (b a).map (d.row a.val).subtype),?_,?_⟩
  · intro y
    unfold P
    rw [map_add,_root_.map_sum,top,Finset.sum_eq_zero,add_zero]
    exact fun a _ => off d (d.index.mp a.property).1 (q a y)
  · filter_upwards [ae_all_iff.mpr r] with x m hx
    refine (reconstruct d (g x)).symm.trans ?_
    unfold P
    rw [h.first]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => congrArg Subtype.val ((m a hx).1))

end QINilpotent.PaperII.RowCriterion
