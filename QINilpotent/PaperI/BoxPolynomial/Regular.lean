module

public import QINilpotent.PaperI.BoxPolynomial.Scalar

/-! Use the logarithmic image of Haar measure to read a polynomial representative pointwise in exponential coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [MeasurableSpace L] [BorelSpace L]

include H in
theorem representative {g : C(G, ℝ)} {p : L → ℂ}
    (h : Represents (μ.map e.exp.symm) (regular μ e univ g) p) :
    ∀ x, g (e.exp x) = (p x).re := by
  have := haar_log e D μ H.smooth
  let v : C(G, ℝ) :=
    ⟨fun y => (p (e.exp.symm y)).re,(h.1.continuous.comp e.exp.symm.continuous).re⟩
  have eq : g = v := by
    apply regular_injective μ (e := e)
    refine LinearMap.ext fun φ => ?_
    have he := congrArg Complex.re (h.2 φ)
    rw [regular_apply,Complex.ofReal_re,← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (pairing_integrable _ φ h.1.continuous)] at he
    rw [regular_apply,regular_apply,he,integral_chart μ e (fun y => φ.val y * v y)]
    refine congrArg Complex.ofReal (integral_congr_ae (ae_of_all _ fun x => ?_))
    change Complex.reCLM (value φ x • p x) = value φ x * (p (e.exp.symm (e.exp x))).re
    rw [e.exp.symm_apply_apply,map_smul,smul_eq_mul]
    rfl
  intro x
  rw [eq]
  change (p (e.exp.symm (e.exp x))).re = _
  rw [e.exp.symm_apply_apply]

end QINilpotent.PaperI.Geometry
