module

public import QINilpotent.PaperII.Flow.Generator

/-! The inverse time map gives properness and a common compact set
for the supports as time varies over a compact interval. -/
@[expose] public section
namespace QINilpotent.PaperII.Flow
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {N M E : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ExpChart N M} {j : E →ₗ[ℝ] M} {D' : Dilations N} {c' : ℕ}
    {π : N →* G} {A : E →ₗ[ℝ] V} {P : G → E} {v : V} {n : N}
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ M]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E]
    {H : Stratified e D i c} {K : Stratified d D' j c'}
    {Φ : ℝ × N → N}

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem Moves.closed (h : Moves e i d j π P v Φ) (K : Stratified d D' j c') (t : ℝ) :
    IsClosedEmbedding (fun n => Φ (t,n)) := by
  let a : N ≃ₜ N :=
    { toFun := fun n => Φ (t,n)
      invFun := fun n => Φ (-t,n)
      left_inv := h.back K t
      right_inv := fun n => by simp only [← h.add K,neg_add_cancel,h.zero]
      continuous_toFun := h.cont.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := h.cont.comp (continuous_const.prodMk continuous_id) }
  exact a.isClosedEmbedding

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
theorem Moves.window (h : Moves e i d j π P v Φ) (K : Stratified d D' j c')
    {φ : N → ℝ} (cp : HasCompactSupport φ) (t : ℝ) :
    ∃ U : Set N, IsCompact U ∧ ∀ s ∈ closedBall t 1, ∀ n, n ∉ U → φ (Φ (s,n)) = 0 := by
  let b (p : ℝ × N) := Φ (-p.1,p.2)
  have c : Continuous b := h.cont.comp (continuous_fst.neg.prodMk continuous_snd)
  refine ⟨_,((isCompact_closedBall t 1).prod cp.isCompact).image c,fun s m n a => ?_⟩
  by_contra r
  exact a ⟨(s,Φ (s,n)),⟨m,subset_tsupport _ r⟩,h.back K s n⟩

end QINilpotent.PaperII.Flow
