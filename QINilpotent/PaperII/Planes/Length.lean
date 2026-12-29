module

public import QINilpotent.PaperII.Planes.Window

/-! The volume comparison is sharp in both directions. A single
strict decrease in length would leave an open set of positive measure
between two sets of the same finite volume. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A B : E →ₗ[ℝ] V} {p q : V →ₗ[ℝ] E}

theorem range_le (a : Projects A (LinearMap.range p)) (b : Projects B (LinearMap.range q))
    (i : Function.Injective p) (j : Function.Injective q)
    (u : (A.comp p).det = (A.comp q).det) (v : (B.comp p).det = (B.comp q).det) :
    LinearMap.range q ≤ LinearMap.range p := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let μ : Measure V := addHaar
  rintro _ ⟨x,rfl⟩
  apply (a.exact_on _).mp
  by_contra n
  obtain ⟨r,m,t⟩ := exists_between (lt_of_le_of_ne (a.bound (q x)) n)
  have l : window q r ⊆ window (A.comp q) r := fun y h => (a.bound _).trans h
  have k : window p r ⊆ window (B.comp p) r := fun y h => (b.bound _).trans h
  have h : μ (window (A.comp q) r) ≤ μ (window q r) := by
    rw [a.volume μ r i u,← b.volume μ r j v.symm]
    exact measure_mono k
  have fin : μ (window q r) < ⊤ := by
    apply lt_of_le_of_lt (measure_mono l)
    rw [window_vol μ r (u ▸ a.nonzero i : (A.comp q).det ≠ 0)]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne)
  have cq := q.toContinuousLinearMap.continuous.norm
  have c : IsClosed (window q r) := isClosed_le cq continuous_const
  have z : μ (window (A.comp q) r \ window q r) = 0 := by
    rw [measure_sdiff l c.measurableSet.nullMeasurableSet fin.ne,tsub_eq_zero_of_le h]
  let W := {y | ‖(A.comp q) y‖ < r} \ window q r
  have o : IsOpen W := (isOpen_lt (A.comp q).toContinuousLinearMap.continuous.norm
    continuous_const).sdiff c
  have w : x ∈ W := ⟨m,not_le.mpr t⟩
  have sub : W ⊆ window (A.comp q) r \ window q r := fun y hz =>
    ⟨(show ‖(A.comp q) y‖ < r from hz.1).le,hz.2⟩
  exact (o.measure_pos μ ⟨x,w⟩).ne' (measure_mono_null sub z)

theorem ranges (a : Projects A (LinearMap.range p)) (b : Projects B (LinearMap.range q))
    (i : Function.Injective p) (j : Function.Injective q)
    (u : (A.comp p).det = (A.comp q).det) (v : (B.comp p).det = (B.comp q).det) :
    LinearMap.range p = LinearMap.range q :=
  le_antisymm (range_le b a j i v.symm u.symm) (range_le a b i j u v)

end QINilpotent.PaperII.Planes
