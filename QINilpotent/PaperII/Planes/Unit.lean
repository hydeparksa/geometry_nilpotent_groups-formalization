module

public import QINilpotent.PaperII.Flow.Extension
public import QINilpotent.Common.Polynomial.Determinant

/-! Two scalar polynomials whose product is one are constant. -/
@[expose] public section
namespace QINilpotent.PaperII.Planes
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Flow



open Polynomial

theorem univariate {f : ℝ → ℝ} (p : PolynomialMap f) :
    ∃ a : Polynomial ℝ, ∀ t, f t = a.eval t := by
  induction p with
  | const v => exact ⟨C v,fun t => (eval_C).symm⟩
  | add _ _ h k =>
    obtain ⟨a,u⟩ := h
    obtain ⟨b,v⟩ := k
    exact ⟨a+b,fun t => by simp only [u t,v t,eval_add]⟩
  | factor l _ h =>
    obtain ⟨a,u⟩ := h
    refine ⟨X * C (l 1) * a,fun t => ?_⟩
    have e : l t = t * l 1 := by simpa using l.map_smul t 1
    simp only [eval_mul,eval_X,eval_C,e,u,smul_eq_mul]

theorem constant {f g : ℝ → ℝ} (p : PolynomialMap f) (q : PolynomialMap g)
    (h : ∀ t, f t * g t = 1) (t : ℝ) : f t = f 0 := by
  obtain ⟨a,u⟩ := univariate p
  obtain ⟨b,v⟩ := univariate q
  have d : a * b = 1 := Polynomial.funext fun r => by
    rw [eval_one,eval_mul,← u,← v,h]
  have z : IsUnit a := ⟨⟨a,b,d,mul_comm b a ▸ d⟩,rfl⟩
  rw [u,u 0,eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit z),eval_C,eval_C]

end QINilpotent.PaperII.Planes
