module

public import QINilpotent.PaperI.ExampleWaves.Cubic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The mixed cubic coefficient is the negative Dirichlet integral of the first cut-off. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

open MeasureTheory

theorem on_unit {f : ℝ → ℝ} (h : Continuous f) :
    Integrable f (volume.restrict (Ico 0 1)) :=
  h.integrableOn_Icc.mono_set Ico_subset_Icc_self

theorem positive {f : ℝ → ℝ} (h : Continuous f) (pos : ∀ x ∈ Ico (0:ℝ) 1, 0 ≤ f x)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (ne : f x ≠ 0) :
    0 < ∫ y in Ico (0:ℝ) 1, f y := by
  refine (integral_pos_iff_support_of_nonneg_ae ?_ (on_unit h)).mpr ?_
  · exact (ae_restrict_mem measurableSet_Ico).mono pos
  have hs : IsOpen (Function.support f) := isOpen_ne_fun h continuous_const
  rw [Measure.restrict_apply hs.measurableSet]
  exact ((hs.inter isOpen_Ioo).measure_pos volume ⟨x,ne,hx⟩).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Ico_self))

noncomputable def energyA := ∫ y in Ico (0:ℝ) 1, deriv A y^2

theorem energy_pos : 0 < energyA := by
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope A (by norm_num : (0:ℝ) < 1/2)
    smoothA.continuous.continuousOn (smoothA.differentiable (by simp)).differentiableOn
  have h : A 0 = 0 := (flat (by norm_num [middle])).1
  refine positive (smoothA'.continuous.pow 2) (fun _ _ => sq_nonneg _)
    (x := x) ⟨hx.1,by linarith [hx.2]⟩ ?_
  norm_num [he,h,centre]

theorem cubic_negative : avg cubic = -energyA := by
  rw [avg_outer cubic_cont]
  simp only [cubic_mean]
  let g (y : ℝ) := deriv A y^2 + A y * deriv (deriv A) y
  have hg (y : ℝ) : HasDerivAt (fun s => A s * deriv A s) (g y) y := by
    simpa only [g,sq] using!
      ((smoothA.differentiable (by simp) y).hasDerivAt.mul
        (smoothA'.differentiable (by simp) y).hasDerivAt)
  have hc : Continuous g := (smoothA'.continuous.pow 2).add
    (smoothA.continuous.mul (ContDiff.deriv' (by simpa using smoothA' :
      ContDiff ℝ (∞+1) (deriv A))).continuous)
  have he := ftc zero_le_one hg hc
  rw [(flat (s := 1) (by norm_num [middle])).1,
    (flat (s := 0) (by norm_num [middle])).1,zero_mul,zero_mul,sub_zero] at he
  have eq (y : ℝ) : density y/2 = (1/2)*g y-deriv A y^2 := by unfold density g; ring
  simp only [eq]
  rw [integral_sub (g := fun y => deriv A y^2) ((on_unit hc).const_mul _) (on_unit (smoothA'.continuous.pow 2)),
    integral_const_mul,he,mul_zero,zero_sub]
  rfl

end QINilpotent.PaperI.Examples.Contact.Waves
