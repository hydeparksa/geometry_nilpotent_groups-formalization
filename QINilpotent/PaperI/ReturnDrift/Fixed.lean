module

public import QINilpotent.PaperI.ReturnDrift.Speed

/-! The drift is invariant. Along a fixed line the derivative of the smoothed slope tends uniformly to zero on compact intervals. Each letter allows its own small loss in the old cost. -/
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

variable {G L V ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {σ : DyadicLaw G} {w : ι → L} {a : ι → ℝ}
    {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    {φ ψ : Kernel e} {m : ℕ}
variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
    [IsHaarMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Action G (Hilbert μ)} {x y : Hilbert μ} {f : G → Hilbert μ}
    {s : ℝ} {α : ι → Hilbert μ}
variable [FiniteDimensional ℝ L] [IsProbabilityMeasure μ]
    {K : ℝ≥0∞ → ℝ} {a₀ b k : ℝ} {d : Mode}
variable (hf : Continuous f) (err : DefectCost σ S f s) (P : Spatial S)
variable [IsInvInvariant ν] (law : smoothLaw e)
    (l : Letters σ e w a) {v : L}
    (old : ∀ b : ℝ, a₀ < b → BoxCost b (sample σ f))

include l old hf in
theorem speed_constant (v : L) (φ : Kernel e) (j : ι) (t : ℝ) :
    Tendsto (fun n => speedAt ν law σ f v a₀ φ n (e.exp (t • w j)) -
      speedAt ν law σ f v a₀ φ n 1) atTop (𝓝 0) := by
  let k := a₀ + a j/2
  have ha := l.positive j
  have hb : a₀ < k := by unfold k; linarith
  have h := smooth_box hf ν (old k hb) (diff law (w j) (diff law v φ))
  obtain ⟨K,_,b⟩ := line_box (F := fun n g =>
    smoothAt ν σ f n g (diff law (w j) (diff law v φ))) l j |t| h
  let z (n : ℕ) (u : ℝ) := speedAt ν law σ f v a₀ φ n (e.exp (u • w j))
  have a₁ (n : ℕ) (u : ℝ) (hu : u ∈ Icc (-|t|) |t|) :
      ‖deriv (z n) u‖ ≤ K 2 * (2^n : ℝ)^(k - (a₀ + a j)) := by
    have d := speed_line hf ν law l v a₀ j φ n u
    have eu := (abs_le.mpr hu).trans (le_mul_of_one_le_right (abs_nonneg t)
      (Real.one_le_rpow (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n)) ha.le))
    rw [d.deriv,norm_smul,Real.norm_of_nonneg (by positivity),Real.rpow_sub (by positivity),
      div_eq_mul_inv,← mul_assoc,mul_comm _ (((2^n : ℝ)^(a₀+a j))⁻¹)]
    exact mul_le_mul_of_nonneg_left (b n u eu).norm (by positivity)
  have B (n : ℕ) := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_deriv_le
    (f := z n) (fun u _ => (speed_line hf ν law l v a₀ j φ n u).differentiableAt)
    (a₁ n) (abs_le.mp (by simpa only [abs_zero] using abs_nonneg t : |(0:ℝ)| ≤ |t|))
    (abs_le.mp (le_refl |t|))
  simp only [z,zero_smul,e.zero,sub_zero] at B
  have hd : k - (a₀ + a j) < 0 := by unfold k; linarith
  have lim := ((length_vanishes hd).const_mul (K 2)).mul_const ‖t‖
  rw [mul_zero,zero_mul] at lim
  exact squeeze_zero_norm B lim

include err P l old in
theorem speed_fixed_line [IsMulRightInvariant ν]
    (hs : s < a₀) (hx : Tendsto (residual ν σ hf law v a₀ φ) atTop (𝓝 x))
    (h : Paid .single (s-a₀) (fun n => residual ν σ hf law v a₀ φ n - x))
    (j : ι) (t : ℝ) : S.T (e.exp (t • w j)) x = x := by
  have b := speed_constant (ν := ν) hf law l old v φ j t
  simp_rw [speedAt_one hf] at b
  have B := b.add hx
  simp only [sub_add_cancel,zero_add] at B
  have c := speed_shift hf err P ν law h
  have d := (fixed_line (F := fun n g => speedAt ν law σ f v a₀ φ n g - S.T g x)
    l j t c).vanishes (sub_neg.mpr hs)
  have D := d.add_const (S.T (e.exp (t • w j)) x)
  simp only [sub_add_cancel,zero_add] at D
  exact tendsto_nhds_unique D B

end QINilpotent.PaperI.Returns
