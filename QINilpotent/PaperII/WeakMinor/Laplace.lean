module

public import QINilpotent.PaperII.FormSpan.Orbit

/-! Expand along one row. The cofactor field is independent
of that row, so integration by parts removes precisely the
derivative which is being changed. -/
@[expose] public section
namespace QINilpotent.PaperII.WeakMinor
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {a b χ f g : E → ℝ} {Y : E → E} {k l : ℝ≥0} {x : E}
    {d : ℕ} {v : Fin (d+1) → E} {w : Fin d → E} {j : Fin (d+1)}
    {u : Fin (d+1) → E → ℝ} {r : Fin d → E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem laplace (u : Fin (d+1) → E → ℝ) (v : Fin (d+1) → E) (j : Fin (d+1)) (x : E) :
    (rowMatrix u v x).det =
      sign j * fderiv ℝ (u j) x (cof (j.removeNth u) v x) := by
  rw [Matrix.det_succ_row _ j,cof,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have m : (rowMatrix u v x).submatrix j.succAbove i.succAbove =
      rowMatrix (j.removeNth u) (i.removeNth v) x := rfl
  rw [m,pow_add,map_smul,smul_eq_mul]
  change _ * fderiv ℝ (u j) x (v i) * _ = _
  unfold sign
  ring

theorem int (l : Continuous f) (b : Leaf.Field Y) (c : ContDiff ℝ ∞ χ)
    (p : HasCompactSupport χ) :
    Integrable (fun x => f x * fderiv ℝ χ x (Y x)) μ := by
  simp_rw [mul_comm (f _)]
  refine ((b.int_diff c p).integrableOn.mul_continuousOn l.continuousOn
    (show IsCompact (tsupport χ) from p)).integrable_of_forall_notMem_eq_zero ?_
  intro x e
  simp [fderiv_of_notMem_tsupport ℝ e]

theorem parts (a : Leaf.Field Y) (h : DivFree μ 1 Y) (l : LipschitzWith k f)
    (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) :
    (∫ x, fderiv ℝ f x (Y x) * χ x ∂μ) = -∫ x, f x * fderiv ℝ χ x (Y x) ∂μ := by
  have t : HasCompactSupport (fun y => f y * χ y) := p.mul_left
  obtain ⟨_,u⟩ := compact_lip (mul_local l.locallyLipschitz c) t
  have one : Leaf.Bounded (1 : E → ℝ) := ⟨measurable_const,1,fun _ => by simp⟩
  have z := h.lipschitz one a u t
  have b : Integrable (fun x => fderiv ℝ f x (Y x) * χ x) μ := by
    simpa only [smul_eq_mul,mul_comm] using
      (a.local_diff (μ := μ) l.locallyLipschitz).integrable_smul_left_of_hasCompactSupport c.continuous p
  have d := int (μ := μ) l.continuous a c p
  rw [eq_neg_iff_add_eq_zero,← integral_add b d]
  refine Eq.trans (integral_congr_ae ?_) z
  filter_upwards [l.ae_differentiableAt] with x m
  rw [fderiv_fun_mul m (c.differentiable (by simp) _)]
  simp only [add_apply,smul_apply,Pi.one_apply,one_mul,smul_eq_mul]
  ring

noncomputable def test (μ : Measure E) (χ : E → ℝ) (u : Fin d → E → ℝ) (w : Fin d → E) :=
  ∫ x, (rowMatrix u w x).det * χ x ∂μ

theorem formula (m : LipRows u) (j : Fin (d+1)) (v : Fin (d+1) → E)
    (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) :
    test μ χ u v = -(sign j * ∫ x, u j x * fderiv ℝ χ x (cof (j.removeNth u) v x) ∂μ) := by
  have b : LipRows (j.removeNth u) := fun i => m (j.succAbove i)
  unfold test
  simp_rw [fun x => laplace u v j x,mul_assoc (sign j)]
  rw [integral_const_mul,parts (b.field _) (b.free _) (m j).choose_spec c p,mul_neg]

theorem update (m : LipRows u) (j : Fin (d+1)) (v : Fin (d+1) → E)
    (b : LipschitzWith k f) (c : ContDiff ℝ ∞ χ) (p : HasCompactSupport χ) :
    test μ χ (Function.update u j f) v =
      -(sign j * ∫ x, f x * fderiv ℝ χ x (cof (j.removeNth u) v x) ∂μ) := by
  have t : j.removeNth (Function.update u j f) = j.removeNth u := by
    funext i
    exact Function.update_of_ne (j.succAbove_ne i) _ _
  rw [formula (m.update j b) j v c p,t,Function.update_self]

end QINilpotent.PaperII.WeakMinor
