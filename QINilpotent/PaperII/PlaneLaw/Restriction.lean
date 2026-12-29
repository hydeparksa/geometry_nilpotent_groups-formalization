module

public import QINilpotent.PaperII.PlaneLaw.Probe

/-! Error in a weak test is controlled by the norm of the restricted form. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {W : Submodule ℝ (Form V d)} {α : Form V d}
variable {f : E → V} {k : ℝ≥0} {β : Form V d}
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {χ : E → ℝ} {v : Fin (d+1) → E} {x : E}
variable {ε : ℝ} {D : Set E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem probe_sub (f : E → V) (χ : E → ℝ) (v : Fin (d+1) → E)
    (α β : Form V d) (x : E) :
    probe f χ v α x - probe f χ v β x = probe f χ v (α - β) x := by
  rw [probe_sum,probe_sum,probe_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem probe_restrict (f : E → V) (χ : E → ℝ) (v : Fin (d+1) → E)
    (α : Form V d) (x : E) :
    probe f χ v α x = probe f χ v (α.compContinuousLinearMap (entry f x)) x := by
  have t : (entry f x).comp (fderiv ℝ f x) = fderiv ℝ f x :=
    ContinuousLinearMap.ext fun y => Submodule.starProjection_eq_self_iff.mpr ⟨y,rfl⟩
  change _ = wedge _ (α.compContinuousLinearMap ((entry f x).comp (fderiv ℝ f x))) v
  rw [t]
  rfl

theorem error (l : LipschitzWith k f) (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ)
    (m : MeasurableSet D) (u : ∀ x ∈ D, ‖(α - β).compContinuousLinearMap (entry f x)‖ < ε)
    (z : ∫ x in D, probe f χ v β x ∂μ = 0) :
    ‖∫ x in D, probe f χ v α x ∂μ‖ ≤ ε * ∫ x in D, cost k χ v x ∂μ := by
  rw [← sub_zero (∫ x in D, probe f χ v α x ∂μ),← z,
    ← integral_sub (probe_int l c p _ _).integrableOn (probe_int l c p _ _).integrableOn,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((cost_int k c p v).integrableOn.const_mul ε) ?_
  filter_upwards [ae_restrict_mem m] with x a
  rw [probe_sub,probe_restrict f χ v (α - β)]
  exact (probe_bound l χ v _ x).trans
    (mul_le_mul_of_nonneg_right (u x a).le (by unfold cost; positivity))

end QINilpotent.PaperII.PlaneTest
