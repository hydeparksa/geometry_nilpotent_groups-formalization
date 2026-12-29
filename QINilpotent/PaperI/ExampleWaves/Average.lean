module

public import QINilpotent.PaperI.ExampleWaves.Reflection

/-! Normalised strip averages, in either order. The interval convention agrees with the suspension law. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

open MeasureTheory

noncomputable def measure : Measure Plane :=
  (volume.restrict (Ico 0 (2*π))).prod (volume.restrict (Ico 0 1))

noncomputable def avg (f : Plane → ℝ) : ℝ := (2*π)⁻¹ * ∫ p, f p ∂measure

noncomputable def circle (f : ℝ → ℝ) : ℝ := (2*π)⁻¹ * ∫ x in Ico 0 (2*π), f x

variable {f g : Plane → ℝ}

theorem integrable (h : Continuous f) : Integrable f measure := by
  rw [measure,Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)

theorem avg_outer (hf : Continuous f) :
    avg f = ∫ y in Ico (0:ℝ) 1, circle (fun x => f (x,y)) := by
  simp only [avg,circle,measure] at *
  rw [integral_prod_symm f (integrable hf),integral_const_mul]

theorem avg_inner (hf : Continuous f) :
    avg f = circle (fun x => ∫ y in Ico (0:ℝ) 1, f (x,y)) := by
  rw [avg,measure,integral_prod f (integrable hf)]
  rfl

theorem avg_sub (hf : Continuous f) (hg : Continuous g) :
    avg (fun p => f p - g p) = avg f - avg g := by
  rw [avg,integral_sub (integrable hf) (integrable hg),mul_sub]
  rfl

theorem avg_add (hf : Continuous f) (hg : Continuous g) :
    avg (fun p => f p + g p) = avg f + avg g := by
  rw [avg,integral_add (integrable hf) (integrable hg),mul_add]
  rfl

theorem avg_scale (c : ℝ) (f : Plane → ℝ) :
    avg (fun p => c * f p) = c * avg f := by
  rw [avg,integral_const_mul,mul_left_comm]
  rfl

theorem circle_const (c : ℝ) : circle (fun _ => c) = c := by
  rw [circle,setIntegral_const,measureReal_def,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  rw [avg_outer continuous_const]
  simp [circle_const,measureReal_def,Real.volume_Ico]

theorem ftc {f g : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (∫ x in Ico 0 a, g x) = f a - f 0 := by
  rw [integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le ha]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) (hg.intervalIntegrable _ _)

end QINilpotent.PaperI.Examples.Contact.Waves
