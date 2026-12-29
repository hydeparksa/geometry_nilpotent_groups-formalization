module

public import QINilpotent.PaperI.AuditAngular.Gap

/-! The inverse norm is approached on a sequence where the second derivative is almost scalar. Only skew symmetry and the definition of the norm enter here. -/
@[expose] public section
namespace QINilpotent.PaperI.Angular
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

open Threshold Frequency Real
universe u

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} {Y : L} {x y z : E}
    {p r s : ℝ}
variable [CompleteSpace E] {hS : S.Strong} {M V : Space S}

omit [CompleteSpace E] in
theorem residual (d : S.HasD e Y x y) (d' : S.HasD e Y y z)
    (hz : ‖z‖ = 1) (b : ‖x‖ ≤ p * ‖y‖) :
    ‖x + p^2 • z‖ ^ 2 ≤ p^4 - p^2 * ‖y‖^2 := by
  have h := d.skew d'
  rw [real_inner_self_eq_norm_sq] at h
  have k := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow] at k
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hz,mul_one,
    Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [congrArg (fun t => p^2 * t) h]

structure Active (hS : S.Strong) (e : ExpChart G L) (V : Space S) (Y : L) (p : ℝ) : Prop where
  pos : 0 < p
  estimate : ∀ x ∈ V.W, ∀ y, S.HasD e Y x y → ‖x‖ ≤ p * ‖y‖
  sequence : ∃ v : ℕ → E, (∀ n, v n ∈ V.W) ∧ Tendsto (fun n => ‖v n‖) atTop (𝓝 (p^2)) ∧
    ∀ r : ℝ, 0 < r → Tendsto (fun n => ⟪v n,mean hS e Y r (v n)⟫)
      atTop (𝓝 (sinc (p⁻¹*r) * (p^2)^2))

theorem active (g : Gap e S Y V) (hS : S.Strong) (hx : x ∈ V.W) (ne : x ≠ 0) :
    ∃ p, Active hS e V Y p := by
  obtain ⟨y,hy,d⟩ := g.primitive hS hx
  have nz : y ≠ 0 := by
    rintro rfl
    exact ne (zero_derivative d)
  let p := sSup (ratios e S Y V)
  have hp : 0 < p := (div_pos (norm_pos_iff.mpr nz) (norm_pos_iff.mpr ne)).trans_le
    (le_csSup g.bounded (ratio hy d ne))
  obtain ⟨u,_,t,h⟩ := exists_seq_tendsto_sSup ⟨_,ratio hy d ne⟩ g.bounded
  choose v hv z dv hz vu using (show ∀ n : ℕ, ∃ v ∈ V.W,
    ∃ z, S.HasD e Y v z ∧ ‖z‖ = 1 ∧ ‖v‖ = u n from h)
  choose w hw dw using (fun n => g.primitive hS (hv n))
  have a : Tendsto (fun n => ‖w n + p^2 • z n‖ ^ 2) atTop (𝓝 0) := by
    have q := (t.pow 2).const_mul (p^2)
    have k : Tendsto (fun n => p^4 - p^2 * u n ^ 2) atTop (𝓝 0) := by
      convert q.const_sub (p^4) using 2
      unfold p
      ring
    refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_) k
    rw [← vu]
    exact residual (dw n) (dv n) (hz n) (g.best (hw n) (dw n))
  have b : Tendsto (fun n => ‖w n + p^2 • z n‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using a.sqrt
  have c : Tendsto (fun n => ‖w n‖) atTop (𝓝 (p^2)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) b
    have t := abs_norm_sub_norm_le (w n) (-((p:ℝ)^2 • z n))
    rw [norm_neg,norm_smul,hz,mul_one,Real.norm_of_nonneg (sq_nonneg p),sub_neg_eq_add] at t
    rw [Real.norm_eq_abs]
    exact t
  refine ⟨p,hp,fun _ h _ e => g.best h e,w,hw,c,fun r hr => ?_⟩
  have q := c.mul ((b.const_mul p⁻¹).mul_const r)
  rw [mul_zero,zero_mul,mul_zero] at q
  have a := (c.pow 2).const_mul (sinc (p⁻¹*r))
  suffices wlim : Tendsto (fun n => ⟪w n,mean hS e Y r (w n)⟫ - sinc (p⁻¹*r) * ‖w n‖^2)
      atTop (𝓝 0) from by simpa only [sub_add_cancel,zero_add] using wlim.add a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => approx_coefficient hS (dw n) (dv n) hp hr) q

end QINilpotent.PaperI.Angular
