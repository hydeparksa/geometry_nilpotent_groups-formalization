module

public import QINilpotent.PaperII.PlaneLaw.Partition

/-! The scalar weak test and its integrable bound. -/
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

noncomputable def probe (f : E → V) (χ : E → ℝ) (v : Fin (d+1) → E)
    (α : Form V d) (x : E) : ℝ :=
  wedge (fderiv ℝ χ x) (α.compContinuousLinearMap (fderiv ℝ f x)) v

noncomputable def cost (k : ℝ≥0) (χ : E → ℝ) (v : Fin (d+1) → E) (x : E) : ℝ :=
  ∑ i, ‖sign i * fderiv ℝ χ x (v i)‖ * ∏ j, (k:ℝ) * ‖i.removeNth v j‖

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem probe_sum (f : E → V) (χ : E → ℝ) (v : Fin (d+1) → E) (α : Form V d) (x : E) :
    probe f χ v α x =
      ∑ i, (sign i * fderiv ℝ χ x (v i)) * minor f α (i.removeNth v) x := by
  rw [probe,Forms.wedge_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [sign,zsmul_eq_mul,mul_assoc,minor]

omit [FiniteDimensional ℝ E] in
theorem probe_int (l : LipschitzWith k f) (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ)
    (v : Fin (d+1) → E) (α : Form V d) : Integrable (probe f χ v α) μ := by
  simp_rw [funext (probe_sum f χ v α)]
  apply integrable_finsetSum
  intro i _
  simp_rw [mul_comm (sign i * _)]
  exact (WeakMinor.minor_bounded l α _).mul_int ((test_integrable c p (v i)).const_mul _)

omit [FiniteDimensional ℝ E] in
theorem cost_int (k : ℝ≥0) (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ)
    (v : Fin (d+1) → E) : Integrable (cost k χ v) μ := by
  unfold cost
  exact integrable_finsetSum _ fun i _ =>
    ((test_integrable c p (v i)).const_mul (sign i)).norm.mul_const _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V] in
theorem probe_bound (l : LipschitzWith k f) (χ : E → ℝ) (v : Fin (d+1) → E)
    (α : Form V d) (x : E) : ‖probe f χ v α x‖ ≤ ‖α‖ * cost k χ v x := by
  rw [probe_sum,cost,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,mul_left_comm ‖α‖]
  exact mul_le_mul_of_nonneg_left (minor_bound l α _ x) (norm_nonneg _)

end QINilpotent.PaperII.PlaneTest
