module

public import QINilpotent.PaperI.ReturnDrift.Integrated

/-! The smoothed slope differs from the translated limiting slope by a negative-height cost throughout a box. -/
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
variable (ν : Measure G) [IsHaarMeasure ν] (law : smoothLaw e)
    (l : Letters σ e w a) {v : L}

noncomputable def speedAt (σ : DyadicLaw G) (f : G → Hilbert μ)
    (v : L) (a : ℝ) (φ : Kernel e) (n : ℕ) (g : G) :=
  ((2^n : ℝ)^a)⁻¹ • smoothAt ν σ f n g (diff law v φ)

omit [FiniteDimensional ℝ L] [IsProbabilityMeasure μ] in
theorem speedAt_one (σ : DyadicLaw G) (v : L) (a : ℝ) (φ : Kernel e) (n : ℕ) :
    speedAt ν law σ f v a φ n 1 = residual ν σ hf law v a φ n := by
  rw [speedAt,smoothAt_one ν σ hf,residual]

include err P in
theorem speed_shift [IsInvInvariant ν] [IsMulRightInvariant ν]
    (h : Paid .single (s-a₀) (fun n => residual ν σ hf law v a₀ φ n - x)) :
    BoxCost (s-a₀) (fun n g => speedAt ν law σ f v a₀ φ n (σ.act n g) - S.T (σ.act n g) x) := by
  have E := defect_box hf err ν (diff law v φ)
  simp only [OrthogonalAction.integral_diff,zero_smul,sub_zero] at E
  have B := shift_paid σ P h
  intro K hK
  rw [sub_eq_add_neg]
  refine (((E K hK).power (-a₀)).add (B K hK)).congr fun n g _ => ?_
  rw [speedAt,residual,Real.rpow_neg (by positivity),smul_sub,map_sub,map_smul,sub_add_sub_cancel]

variable [IsInvInvariant ν]

include l hf in
omit [IsProbabilityMeasure μ] in
theorem smooth_line (j : ι) (φ : Kernel e) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => smoothAt ν σ f n (e.exp (r • w j)) φ)
      (speedAt ν law σ f (w j) (a j) φ n (e.exp (t • w j))) t := by
  simpa only [one_mul,zpow_natCast] using! smoothAt_deriv ν law l hf n 1 j φ t

include l hf in
omit [IsProbabilityMeasure μ] in
theorem speed_line (v : L) (a₀ : ℝ) (j : ι) (φ : Kernel e) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => speedAt ν law σ f v a₀ φ n (e.exp (r • w j)))
      (((2^n : ℝ)^(a₀+a j))⁻¹ • smoothAt ν σ f n (e.exp (t • w j))
        (diff law (w j) (diff law v φ))) t := by
  have h := (smooth_line hf ν law l j (diff law v φ) n t).const_smul (((2^n : ℝ)^a₀)⁻¹)
  rw [Real.rpow_add (by positivity),mul_inv]
  simpa only [speedAt,smul_smul] using! h

end QINilpotent.PaperI.Returns
