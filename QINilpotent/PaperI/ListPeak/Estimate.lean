module

public import QINilpotent.PaperI.ListPeak.Truncation

/-! The scalar maximal estimate on the probability space. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {f g : ι → Hilbert μ} {s : Finset ι}
variable {A : ℤ → Hilbert μ →L[ℝ] Hilbert μ} {M C : ℝ} {d : ℤ}
    {u : ℤ → Hilbert μ} {t : Finset ℤ}

theorem excess_le {H : Ω → ℝ} {a : ℝ} (hy : 0 ≤ y)
    (b : ∀ᵐ ω ∂μ, H ω ≤ y ω + a) :
    (∫ ω, max (H ω - a) 0 ^ 2 ∂μ) ≤ ‖y‖ ^ 2 := by
  rw [norm_sq_eq]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (Lp.memLp y).integrable_sq ?_
  filter_upwards [b,(Lp.coeFn_nonneg y).mpr hy] with ω hb nn
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_iff_le_add.mpr hb) nn) _

noncomputable def maxCost (M C : ℝ) (p : ℝ≥0∞) :=
  p.toReal * (1+M) + (1+p.toReal) * (2*C) * Real.exp 1

namespace Averages

variable [IsProbabilityMeasure μ] (h : Averages A M C d)
    (mass : ∀ i c, A i (Lp.const 2 μ c) = Lp.const 2 μ (M*c))
include h mass

theorem local_maximal (t : Finset ℤ) (x : Hilbert μ) :
    Local μ (2*C) (peakField t (fun i => A i x)) x (fun ω => (1+M) * |x ω|) := by
  intro a ha
  let f i := A i x
  let B := {ω | a < peakField t f ω + (1+M) * |x ω|}
  have hB : NullMeasurableSet B μ := (measurableSet_lt measurable_const
    ((peakField_measurable t f).add (measurable_const.mul
      (Lp.stronglyMeasurable x).measurable.norm))).nullMeasurableSet
  have out (ω : Ω) (n : ω ∉ B) : (1+M) * |x ω| ≤ a :=
    (le_add_of_nonneg_left (peakField_nonneg t f ω)).trans (le_of_not_gt n)
  let y := onEvent hB x
  let z := peak t (fun i => A i y)
  have e : peak t f ≤ z + Lp.const 2 μ a := h.truncate mass t x ha hB out
  have b : ∀ᵐ ω ∂μ, peakField t f ω ≤ z ω + a := by
    filter_upwards [(Lp.coeFn_le _ _).mpr e,peak_ae t f,Lp.coeFn_add z (Lp.const 2 μ a),
      Lp.coeFn_const 2 μ a] with ω he hf hz hc
    rw [hf,hz,Pi.add_apply,hc] at he
    exact he
  apply (excess_le (show 0 ≤ z from peak_nonneg _ _) b).trans
  have k := pow_le_pow_left₀ (norm_nonneg _) (h.maximal t y) 2
  rw [mul_pow,show ‖y‖ ^ 2 = _ from norm_event_sq hB x] at k
  exact k

theorem maximum (t : Finset ℤ) (m : HasMoments μ (x : Ω → ℝ))
    (images : ∀ i ∈ t, HasMoments μ (A i x : Ω → ℝ))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞) :
    lpNorm (peakField t (fun i => A i x)) p μ ≤ maxCost M C p * lpNorm x p μ := by
  have hm := h.positive
  have he := lp_scalar (μ := μ) p (1+M) (fun ω => |x ω|)
  rw [show lpNorm (fun ω => |x ω|) p μ = lpNorm x p μ from lpNorm_abs m.meas _,
    abs_of_nonneg (by positivity : 0 ≤ 1+M)] at he
  exact (h.local_maximal mass t x).relative (peak_moments images) m (m.abs.scale (1+M))
    (peakField_nonneg _ _) (fun ω => mul_nonneg (by positivity) (abs_nonneg _))
    (mul_nonneg (by norm_num) h.enlarge) hp ht he.le

end Averages

end QINilpotent.PaperI.Transfer
