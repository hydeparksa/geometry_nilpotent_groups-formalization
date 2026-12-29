module

public import QINilpotent.PaperI.AuditSystems.Action

/-! Recovery from all horizontal derivatives for arbitrary samples. Polynomial coefficients and invariant derivatives act on the same error submodule. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.WeakTests
open Module Set
open Scaling Filter Topology MeasureTheory Measure PaperII PaperII.Weak Metric
open QINilpotent.PaperI.Estimates.Uniform
open scoped RealInnerProductSpace ENNReal Pointwise ContDiff

variable {G L Ω : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace L] {ν : Measure L} {q : Bool}
variable {u : Samples e Ω} [IsTopologicalGroup G] [FiniteDimensional ℝ L]
    [BorelSpace L] [IsAddHaarMeasure ν]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ} (H : Stratified e δ i c)
    [IsProbabilityMeasure μ]

omit [MeasurableSpace Ω] [MeasurableSpace L] [BorelSpace L] [IsAddHaarMeasure ν]
    [IsProbabilityMeasure μ] in
theorem op_bracket (x y : L) :
    op Ω (stratifiedLaw H) (e.ad x y) =
      op Ω (stratifiedLaw H) x * op Ω (stratifiedLaw H) y -
      op Ω (stratifiedLaw H) y * op Ω (stratifiedLaw H) x := by
  have eq : bracket H.triangular x y = e.ad x y := (ExpChart.ad_deriv_apply H.smooth x y).deriv
  rw [← eq]
  refine LinearMap.ext fun u => LinearMap.ext fun φ => ?_
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,op_apply,← testField_bracket _ H.triangular,
    map_sub,neg_sub,neg_neg]

theorem Good.directions {ι : Type*} (v : Basis ι ℝ V)
    (h : ∀ j, Good μ q ν (op Ω (stratifiedLaw H) (i (v j)) u)) (x : L) :
    Good μ q ν (op Ω (stratifiedLaw H) x u) := by
  let R := (space e μ q ν).comap ((op Ω (stratifiedLaw H)).flip u)
  have gen : ⊤ ≤ R.comap i := by
    rw [← v.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact h j)
  have hy (z : V) : Good μ q ν (op Ω (stratifiedLaw H) (i z) u) := gen (Submodule.mem_top)
  have eq : R = ⊤ := by
    apply H.eq_top
    · exact hy
    intro z y h'
    change Good μ q ν (op Ω (stratifiedLaw H) y u) at h'
    change Good μ q ν (op Ω (stratifiedLaw H) (e.ad (i z) y) u)
    rw [op_bracket H,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact (space e μ q ν).sub_mem (h'.derivative H _) ((hy z).derivative H _)
  exact (show x ∈ R by rw [eq]; exact Submodule.mem_top)

theorem Good.of_generators {ι : Type*} (v : Basis ι ℝ V)
    (h : ∀ j, Good μ q ν (op Ω (stratifiedLaw H) (i (v j)) u)) : Good μ q ν u := by
  apply Good.of_ordinary
  intro x
  change act Ω (ordinary x) u ∈ space e μ q ν
  induction x using H.layer_induction with
  | mem m x hx =>
    let f (j : ℕ) (k : Fin (finrank ℝ L)) :=
      act Ω (timesTest (coeff_smooth H x j k)) (op Ω (stratifiedLaw H) (axisLayer H j k) u)
    have eq : act Ω (ordinary x) u = -(∑ j ∈ Finset.range c, ∑ k, f j k) := by
      refine LinearMap.ext fun φ => ?_
      change u (ordinary x φ) = _
      rw [test_frame H hx]
      have app (T : End ℝ (Kernel e)) (U : Samples e Ω) : act Ω T U φ = U (T φ) := rfl
      simp only [_root_.map_sum,LinearMap.neg_apply,LinearMap.sum_apply,f,app,
        op_apply,Finset.sum_neg_distrib,neg_neg]
    rw [eq]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun j _ => Submodule.sum_mem _
      (fun k _ => ?_)))
    exact (Good.directions H v h _).times H (coeff_smooth H _ _ _) (coeff_scales H hx j k)
  | zero =>
    have eq : ordinary (e := e) (Ω := univ) (0 : L) = 0 := by
      refine LinearMap.ext fun φ => value_ext fun x => ?_
      rw [ordinary_value,map_zero]
      rfl
    rw [eq,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add v w a b =>
    have eq : ordinary (e := e) (Ω := univ) (v+w) = ordinary v + ordinary w := by
      refine LinearMap.ext fun φ => value_ext fun x => ?_
      change value _ x = value _ x + value _ x
      rw [ordinary_value,ordinary_value,ordinary_value,map_add]
    rw [eq,map_add,LinearMap.add_apply]
    exact Submodule.add_mem _ a b

end QINilpotent.PaperI.Estimates.WeakTests
