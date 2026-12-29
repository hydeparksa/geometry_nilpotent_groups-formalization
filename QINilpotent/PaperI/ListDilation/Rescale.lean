module

public import QINilpotent.PaperI.ListDilation.Law
public import QINilpotent.PaperII.Kernel.Rescale

/-! The normalised change of variables for a list. No weighted dimension
or homogeneous basis is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling Measure PaperII
open scoped CompactlySupported ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {σ : DyadicLaw G}

namespace DyadicLaw

variable (σ : DyadicLaw G) (e : ExpChart G L) [FiniteDimensional ℝ L]

theorem det_ne (i : ℤ) : (σ.linear e i).det ≠ 0 := by
  change (σ.linear e i).toLinearMap.det ≠ 0
  exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    (not_not.mpr (LinearMap.ker_eq_bot.mpr (σ.linear_injective e i)))

noncomputable def factor (i : ℤ) := |(σ.linear e i).det|⁻¹

theorem factor_pos (i : ℤ) : 0 < σ.factor e i := inv_pos.mpr (abs_pos.mpr (σ.det_ne e i))

noncomputable def expand (i : ℤ) (f : C_c(G, ℝ)) : C_c(G, ℝ) :=
  ⟨⟨fun g => σ.factor e i * f (σ.act (-i) g),
    continuous_const.mul (f.continuous.comp (σ.cont _))⟩,
    (f.hasCompactSupport'.comp_homeomorph (σ.homeo (-i))).mul_left
      (f := fun _ => σ.factor e i)⟩

omit [FiniteDimensional ℝ L] in
theorem expand_val (i : ℤ) (f : C_c(G, ℝ)) (g : G) :
    σ.expand e i f g = σ.factor e i * f (σ.act (-i) g) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace L] [BorelSpace L]

theorem expand_chart (ν : Measure L) [IsAddHaarMeasure ν]
    (i : ℤ) (f : C_c(G, ℝ)) (v : L → E) :
    (∫ x, σ.expand e i f (e.exp x) • v x ∂ν) =
    ∫ x, f (e.exp x) • v (σ.linear e i x) ∂ν := by
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := σ.linear e i)
    (f' := fun _ => σ.linear e i) ν MeasurableSet.univ
    (fun x _ => (σ.linear e i).hasFDerivAt.hasFDerivWithinAt)
    (σ.linear_injective e i).injOn (fun x => σ.expand e i f (e.exp x) • v x)
  rw [image_univ,(σ.linear_surjective e i).range_eq,setIntegral_univ,setIntegral_univ] at eq
  refine eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [σ.expand_val,σ.linear_exp,σ.inv,smul_smul,factor,
    mul_inv_cancel_left₀ (abs_ne_zero.mpr (σ.det_ne e i))]

variable [MeasurableSpace G] [BorelSpace G] {ν : Measure G}

theorem expand_integral (hν : IsAddHaarMeasure (ν.map e.exp.symm))
    (i : ℤ) (f : C_c(G, ℝ)) (v : G → E) :
    (∫ g, σ.expand e i f g • v g ∂ν) = ∫ g, f g • v (σ.act i g) ∂ν := by
  have eq := σ.expand_chart e (ν.map e.exp.symm) i f (v ∘ e.exp)
  rw [e.exp.symm.measurableEmbedding.integral_map,
    e.exp.symm.measurableEmbedding.integral_map] at eq
  simpa only [e.exp.apply_symm_apply,Function.comp_apply,σ.linear_exp] using eq

end DyadicLaw

end QINilpotent.PaperI.Transfer
