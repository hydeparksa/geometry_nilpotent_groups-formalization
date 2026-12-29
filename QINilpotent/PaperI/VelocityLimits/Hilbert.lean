module

public import QINilpotent.PaperI.VelocityLimits.Coordinates

/-! Passing from moment derivatives to strong derivatives in the Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → Ω → ℝ} {a v : Ω → ℝ} {x : ℝ → Hilbert μ} {z : Hilbert μ} {s : ℝ}

theorem difference_norm {y w z : Hilbert μ} {c : ℝ} {a b d : Ω → ℝ}
    (hy : ⇑y =ᵐ[μ] a) (hw : ⇑w =ᵐ[μ] b) (hz : ⇑z =ᵐ[μ] d) :
    ‖c • (y - w) - z‖ = lpNorm (fun ω => c • (a ω - b ω) - d ω) 2 μ := by
  rw [← size_two]
  apply lp_ae
  filter_upwards [Lp.coeFn_sub (c • (y-w)) z,Lp.coeFn_smul c (y-w),Lp.coeFn_sub y w,
    hy,hw,hz] with ω e g h r u t
  rw [e,Pi.sub_apply,g,Pi.smul_apply,h,Pi.sub_apply,r,u,t]

theorem Rate.hilbert (h : Rate μ f a v) (hx : ∀ t, ⇑(x (s+t)) =ᵐ[μ] f t)
    (hz : ⇑z =ᵐ[μ] v) : HasDerivAt x z s := by
  have he := (hx 0).trans h.start
  rw [add_zero] at he
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_norm_sub_tendsto_zero]
  apply (h.quot.dist (p := 2) (by norm_num) (by norm_num)).congr'
  exact Eventually.of_forall fun t => (difference_norm (c := t⁻¹) (hx t) he hz).symm

theorem Rate.origin (h : Rate μ f a v) (hx : ∀ t, ⇑(x t) =ᵐ[μ] f t)
    (hz : ⇑z =ᵐ[μ] v) : HasDerivAt x z 0 :=
  h.hilbert (fun t => by simpa only [zero_add] using hx t) hz

end QINilpotent.PaperI.Scaling
