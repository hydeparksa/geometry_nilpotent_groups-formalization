module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Topology
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import QINilpotent.Common.Polynomial.Regularity
public import Mathlib.MeasureTheory.Measure.Prod

/-! Almost every point avoids the zero set of a nonzero analytic map.
Draw lines from one nonzero value, then interchange the two
almost-everywhere quantifiers. -/
@[expose] public section
namespace QINilpotent.PaperII.ChartPolynomial
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {f : A → E}

theorem line {f : ℝ → E} (h : AnalyticOnNhd ℝ f univ) (z : f 0 ≠ 0) :
    ∀ᵐ t : ℝ, f t ≠ 0 := by
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ))]
  apply ae_restrict_le_codiscreteWithin MeasurableSet.univ
  rw [mem_codiscreteWithin]
  intro x _
  rw [disjoint_principal_right]
  have u : ∀ᶠ t in 𝓝[≠] x, f t ≠ 0 := by
    by_contra n
    exact z (congrFun (h.eq_of_frequently_eq (g := fun _ => 0) (z₀ := x) (fun _ _ => analyticAt_const) n) 0)
  exact mem_of_superset u fun y j t => t.2 j

variable [MeasurableSpace A] [BorelSpace A]

theorem nonzero (ν : Measure A) [IsAddHaarMeasure ν]
    (h : AnalyticOnNhd ℝ f univ) {a : A} (z : f a ≠ 0) : ∀ᵐ y ∂ν, f y ≠ 0 := by
  have t (v : A) : ∀ᵐ r : ℝ, f (r • v + a) ≠ 0 := by
    apply line
    · intro r _
      exact (h _ (mem_univ _)).comp (f := fun s : ℝ => s • v + a)
        (analyticAt_id.smul analyticAt_const |>.add analyticAt_const)
    simpa using z
  have c := continuousOn_univ.mp h.continuousOn
  have m : MeasurableSet {p : A × ℝ | f (p.2 • p.1 + a) ≠ 0} :=
    (isClosed_eq (c.comp ((continuous_snd.smul continuous_fst).add continuous_const))
      continuous_const).isOpen_compl.measurableSet
  have b := (ae_ae_comm (μ := ν) (ν := volume)
    (p := fun v r => f (r • v + a) ≠ 0) m).mp (ae_of_all _ t)
  have w : ∀ᵐ r : ℝ, r ≠ 0 := by simp [ae_iff]
  obtain ⟨r,n,u⟩ := (w.and b).exists
  have q := (ν.quasiMeasurePreserving_smul (inv_ne_zero n)).comp
    (quasiMeasurePreserving_add_right ν (-a))
  simpa only [Function.comp_apply,smul_inv_smul₀ n,neg_add_cancel_right] using q.ae u

end QINilpotent.PaperII.ChartPolynomial
