module

public import QINilpotent.PaperI.EstimateDrift.Moments

/-! Compact tests under a random shear. A shift in the scale index makes
the transformed support uniform, while ordinary moment order is unchanged. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Drift
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap
open Operator Scaling Geometry.Free

variable {V ι κ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype κ] {c : ℕ} (R : Geometry.Free.Drift V ι κ)
    (F : Geometry.Free.Model V c) (A : GradedScale F.e)
    [MeasurableSpace F.L] [BorelSpace F.L] (ν : Measure F.L) [IsAddHaarMeasure ν]

private theorem linear_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {p : E → ℂ} (h : Poly n p) (L : E →L[ℝ] E) :
    Poly n (fun x => p (L x)) := by
  induction h with
  | zero => exact .zero _
  | const => exact .const _ _
  | add _ _ h k => exact .add h k
  | mul l _ h => exact .mul (l.comp L.toLinearMap) h

variable (z : κ → ℝ) {r : ℝ} (hr : 0 < r) (φ : Kernel F.e)

omit [MeasurableSpace F.L] [BorelSpace F.L] in
include hr in
theorem test_shift {b : ℕ} {D E M : ℝ}
    (hD : 1 ≤ D) (hE : 1 ≤ E)
    (hs : Supported (closedBall 0 M) φ) (hb : SmallTest b 1 φ)
    (lo : ∀ x, r * ‖x‖ ≤ D * ‖A.act r x‖)
    (hi : ‖A.act r‖ ≤ E) (h : ‖R.linear F z‖ ≤ r) (k : ‖R.linear F (-z)‖ ≤ r)
    (hr' : 1 ≤ r) :
    ∃ ψ : Kernel F.e, asSchwartz ψ = A.push (inv_pos.mpr hr) (pull R F z (asSchwartz φ)) ∧
      Supported (closedBall 0 (D*M)) ψ ∧ SmallTest b (r^A.dim * (r*E)^b) ψ := by
  let L := (R.linear F z).comp (A.act r)
  let f := A.push (inv_pos.mpr hr) (pull R F z (asSchwartz φ))
  have eq : (f : F.L → ℝ) = fun x => r^A.dim • value φ (L x) := by
    funext x
    rw [A.push_inv hr]
    rfl
  have supp : tsupport (f : F.L → ℝ) ⊆ closedBall 0 (D*M) := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    have mem : L x ∈ Function.support (value φ) := by
      intro hx'
      exact hx (by rw [eq]; dsimp only; rw [hx',smul_zero])
    have bd := hs (subset_closure mem)
    rw [mem_closedBall,dist_zero_right] at bd ⊢
    have inv : R.linear F (-z) (L x) = A.act r x :=
      (R.equiv F z).symm_apply_apply _
    apply le_of_mul_le_mul_left _ hr
    refine (lo x).trans ?_
    rw [← inv,mul_left_comm r]
    exact mul_le_mul_of_nonneg_left (((R.linear F (-z)).le_opNorm _).trans
      (mul_le_mul k bd (norm_nonneg _) hr.le)) (zero_le_one.trans hD)
  have hc : HasCompactSupport (f : F.L → ℝ) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) supp
  let ψ : Kernel F.e := ofChart f f.smooth' hc (by simp)
  have he : value ψ = (f : F.L → ℝ) := funext fun _ => value_ofChart _ _ _ _
  refine ⟨ψ,?_,by rwa [Supported,he],?_⟩
  · ext x
    rw [asSchwartz_apply,he]
  intro j hj x
  have l := (R.linear F z).opNorm_comp_le (A.act r)
  have lb : ‖L‖ ≤ r * E := l.trans (mul_le_mul h hi (norm_nonneg _) hr.le)
  rw [he,eq,jet_smul (g := fun x => value φ (L x)) ((value_smooth φ).comp L.contDiff),abs_of_pos (pow_pos hr _)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hr _).le
  apply (jet_linear (value_smooth φ) L x j).trans
  exact (mul_le_of_le_one_left (by positivity) (hb j hj _)).trans
    ((pow_le_pow_left₀ (norm_nonneg _) lb _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hr' hE) hj))

theorem cancel_shift {m : ℕ} (hc : Cancels ν m φ) {ψ : Kernel F.e}
    (eq : asSchwartz ψ = A.push (inv_pos.mpr hr) (pull R F z (asSchwartz φ))) :
    Cancels ν m ψ := by
  intro p hp
  simp_rw [← asSchwartz_apply ψ,eq]
  rw [A.integral_push ν]
  have inv (x : F.L) : R.linear F (-z) (R.linear F z x) = x :=
    (R.equiv F z).symm_apply_apply _
  have hx := R.integral F z ν (fun x => value φ x • p (A.act r⁻¹ (R.linear F (-z) x)))
  simp only [inv] at hx
  exact hx.trans (hc _ (linear_poly hp ((A.act r⁻¹).comp (R.linear F (-z)))))

end QINilpotent.PaperI.Estimates.Heat.Drift
