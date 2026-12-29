module

public import QINilpotent.PaperI.ReturnCost.Mode

/-! Summing positive-height potential differences from below. -/
@[expose] public section
namespace QINilpotent.PaperI.Returns
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure Estimates Transfer
open PaperII (Dilations Stratified OrthogonalAction)
open PaperII.OrthogonalAction (diff)
open Areas (Bound BoxCost sample sample_cont paired shifted shifted_cont atHeight atHeight_apply)
open scoped CompactlySupported

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {K : ℝ≥0∞ → ℝ} {x y : Hilbert μ}
    {u v : ℕ → Hilbert μ} {s a b q : ℝ} {d : Mode}

theorem Mode.recurrence (hq : 0 ≤ q) (hl : q < 1)
    (h₀ : PolyMoments μ (u 0)) (h : d.space μ (fun n => ⇑(u (n+1) - q • u n))) :
    d.space μ (fun n => ⇑(u n)) := by
  cases d
  case square => exact Areas.Squares.difference hq hl h₀ h
  case single =>
    have p := Mode.bounded h
    obtain ⟨K,hK,b⟩ := p.bound
    have r : 0 < 1-q := sub_pos.mpr hl
    let J (p : ℝ≥0∞) := (1-q)⁻¹ * K p + size p (u 0)
    have hJ : Allowance J :=
      (hK.scale (inv_nonneg.mpr r.le)).add h₀.allowance
    have A (n : ℕ) : Bound J (u n) := by
      induction n with
      | zero => exact (Bound.of_poly h₀).mono fun p =>
          le_add_of_nonneg_left (mul_nonneg (by positivity) (hK.nonneg p))
      | succ n ih =>
        have D : Bound K (u (n+1) - q • u n) := ⟨p.all n,b n⟩
        have E := D.add (ih.scale hq)
        rw [sub_add_cancel] at E
        refine E.mono fun p => ?_
        have b : K p ≤ (1-q)*J p := by
          unfold J
          rw [mul_add,mul_inv_cancel_left₀ r.ne']
          exact le_add_of_nonneg_right (mul_nonneg r.le (positive _ _))
        linarith
    exact (show BoundedSeq μ (fun n => ⇑(u n)) from
      ⟨fun n => (A n).all,J,hJ,fun n => (A n).le⟩)

theorem Paid.prefix (hs : 0 < s) (h₀ : PolyMoments μ (u 0))
    (h : Paid d s (fun n => u (n+1) - u n)) : Paid d s u := by
  let q := ((2 : ℝ)^s)⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hl : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hs)
  have z : lower s u 0 = u 0 := by simp [lower]
  apply Mode.recurrence hq hl (z.symm ▸ h₀)
  have e (n : ℕ) : lower s u (n+1) - q • lower s u n =
      lower s (fun n => q • (u (n+1) - u n)) n := by
    simp only [lower,q,length_succ,mul_inv,smul_smul,smul_sub,mul_comm]
  simp_rw [e]
  exact h.scale q

theorem length_pow (n : ℕ) (u : ℝ) : ((2^n : ℝ)^u) = ((2 : ℝ)^u)^n := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),mul_comm,
    Real.rpow_mul_natCast (by norm_num)]

theorem contraction (hs : s < 0) : (2 : ℝ)^s < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hs

theorem length_vanishes (hs : s < 0) :
    Tendsto (fun n : ℕ => (2^n : ℝ)^s) atTop (𝓝 0) := by
  simp_rw [length_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (contraction hs)

theorem Paid.vanishes (hs : s < 0) (h : Paid d s u) : Tendsto u atTop (𝓝 0) := by
  obtain ⟨K,_,b⟩ := h.bounds
  apply squeeze_zero_norm (fun n => (b n).norm)
  simpa only [mul_zero] using (length_vanishes hs).const_mul (K 2)

end QINilpotent.PaperI.Returns
