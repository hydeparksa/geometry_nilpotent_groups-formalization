module

public import QINilpotent.PaperII.Degree.Variation

/-! A closed form on a cylinder. In the exterior derivative on the
time vector followed by a spatial frame, the first term differentiates
the integral. Every other term integrates to zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {χ : L → ℝ}
    {U : ℝ × L → Form (ℝ × L) n}

theorem closed_deriv (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hu : ContDiff ℝ ∞ U) (hd : ∀ p, extDeriv U p = 0)
    (v : Fin n → L) (t : ℝ) (kill : ∀ x, fderiv ℝ χ x ≠ 0 → U (t,x) = 0) :
    HasDerivAt (fun s => ∫ x, χ x * U (s,x) (fun j => (0,v j)) ∂ν) 0 t := by
  let w : Fin (n+1) → ℝ × L := Matrix.vecCons (1,0) (fun j => (0,v j))
  let f (j : Fin (n+1)) (p : ℝ × L) := U p (j.removeNth w)
  let d (j : Fin (n+1)) (x : L) := χ x * fderiv ℝ (f j) (t,x) (w j)
  have sm (j) : ContDiff ℝ ∞ (f j) := (simple (j.removeNth w)).contDiff.comp hu
  have int (j) : Integrable (d j) ν :=
    (hχ.continuous.mul (((sm j).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
        hc.mul_right
  have sum (x : L) : ∑ j : Fin (n+1), (-1 : ℝ)^j.val * d j x = 0 := by
    have e := extDeriv_apply (hu.differentiable (by simp) (t,x)) w
    rw [hd] at e
    simp only [FunLike.coe_zero,Pi.zero_apply,zsmul_eq_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one] at e
    simp only [d,f,mul_left_comm _ (χ x),← Finset.mul_sum,← e,mul_zero]
  have zero (j : Fin (n+1)) (_ : j ∈ Finset.univ) (hj : j ≠ 0) :
      (∫ x, (-1 : ℝ)^j.val * d j x ∂ν) = 0 := by
    rw [integral_const_mul]
    obtain ⟨k,rfl⟩ : ∃ k : Fin n, j = k.succ := ⟨j.pred hj,(j.succ_pred hj).symm⟩
    have hs : ContDiff ℝ ∞ (fun x => f k.succ (t,x)) := (sm _).comp
      (contDiff_const.prodMk contDiff_id)
    have h := space_zero ν hχ hc hs (fun x hx => by simp [f,kill x hx]) (v k)
    simp_rw [space_deriv (sm k.succ)] at h
    exact (congrArg ((-1 : ℝ)^k.succ.val * ·) h).trans (mul_zero _)
  have hi := integral_finsetSum (μ := ν) (s := Finset.univ)
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin (n+1)))) => (int j).const_mul ((-1 : ℝ)^j.val))
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) zero] at hi
  simp only [sum,integral_zero,Fin.val_zero,pow_zero,one_mul] at hi
  have der := time_deriv ν hχ.continuous hc (sm 0) t
  rw [show (∫ x, χ x * fderiv ℝ (f 0) (t,x) (1,0) ∂ν) = 0 from hi.symm] at der
  exact der

theorem closed_const (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hu : ContDiff ℝ ∞ U) (hd : ∀ p, extDeriv U p = 0)
    (v : Fin n → L) (kill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, fderiv ℝ χ x ≠ 0 → U (t,x) = 0) :
    (∫ x, χ x * U (0,x) (fun j => (0,v j)) ∂ν) =
    (∫ x, χ x * U (1,x) (fun j => (0,v j)) ∂ν) := by
  have h (t) (ht : t ∈ Icc (0 : ℝ) 1) := closed_deriv ν hχ hc hu hd v t (kill t ht)
  exact (constant_of_has_deriv_right_zero (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    1 (right_mem_Icc.mpr zero_le_one)).symm

end QINilpotent.PaperII.Degree
