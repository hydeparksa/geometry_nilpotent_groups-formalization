module

public import QINilpotent.PaperII.RowCriterion.Next

/-! Choose a maximal list of rows realised on a common positive piece.
A missing row of least height would extend the list. -/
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

def Pass (d : Loss.System J T W) {i : d.row 0 →ₗ[ℝ] L} (H : Stratified e D i c)
    (μ : Measure G) (a : d.indices) :=
  Permits (Z := d.part a.val) (E := d.row a.val) H μ (parameter d a)

theorem no_part (n : d.part a.val = ⊥) : Pass d H μ a := by
  have : Subsingleton (d.part a.val) := by
    rw [n]
    infer_instance
  intro _ _ _ _ _ _ h
  exact no_parameter h

theorem Problem.all (h : Problem d H μ F g u)
    (p : ∀ a : d.indices, d.part a.val ≠ ⊥ → Pass d H μ a) :
    ∃ s, Law H μ F s ∧ 0 < μ s ∧ ∀ a, Known d e μ F g u s a := by
  classical
  have start : Reached d H μ F g u ∅ :=
    ⟨univ,Law.all H μ h.local_map,isOpen_univ.measure_pos μ univ_nonempty,by simp⟩
  let R := {S | Reached d H μ F g u S}
  obtain ⟨S,m,r⟩ := (Set.toFinite R).exists_maximalFor Finset.card _ ⟨∅,start⟩
  have all (t : d.indices) : t ∈ S := by
    by_contra ht
    obtain ⟨a,n,l⟩ := (Set.toFinite {b | b ∉ S}).exists_minimalFor
      (fun b => d.height b.val) _ ⟨t,ht⟩
    have q : Pass d H μ a := by
      by_cases v : d.part a.val = ⊥
      · exact no_part v
      exact p a v
    have d := h.next (a := a) m q (fun b k => of_not_not fun v => k.not_ge (l v k.le))
    have c := r d (Finset.card_le_card (Finset.subset_insert a S))
    rw [Finset.card_insert_of_notMem n] at c
    exact (Nat.not_succ_le_self _) c
  obtain ⟨s,w,o,k⟩ := m
  exact ⟨s,w,o,fun a => k a (all a)⟩

end QINilpotent.PaperII.RowCriterion
