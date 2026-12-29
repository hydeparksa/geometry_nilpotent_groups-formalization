module

public import QINilpotent.PaperI.ListPeak.Maximal

/-! A threshold truncation upgrades maximal L² to every higher moment. -/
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

noncomputable def peakField (s : Finset ι) (f : ι → Hilbert μ) (ω : Ω) : ℝ :=
  peak s (fun i => f i ω)

theorem peakField_nonneg (s : Finset ι) (f : ι → Hilbert μ) (ω : Ω) :
    0 ≤ peakField s f ω := peak_nonneg _ _

theorem peakField_measurable (s : Finset ι) (f : ι → Hilbert μ) :
    Measurable (peakField s f) :=
  peak_measurable fun _ _ => (Lp.stronglyMeasurable _).measurable

namespace Averages

variable (h : Averages A M C d)
include h

theorem mono (n : ℤ) (e : x ≤ y) : A n x ≤ A n y := by
  have b := h.pos n (sub_nonneg.mpr e)
  rwa [map_sub,sub_nonneg] at b

variable [IsProbabilityMeasure μ]
    (mass : ∀ i c, A i (Lp.const 2 μ c) = Lp.const 2 μ (M*c))
include mass

theorem truncate (t : Finset ℤ) (x : Hilbert μ) {a : ℝ} (ha : 0 ≤ a)
    {B : Set Ω} (hB : NullMeasurableSet B μ)
    (out : ∀ ω ∉ B, (1+M) * |x ω| ≤ a) :
    peak t (fun i => A i x) ≤ peak t (fun i => A i (onEvent hB x)) + Lp.const 2 μ a := by
  have hp := h.positive
  have hp' : 0 < 1+M := by linarith
  have eb : onEvent hB.compl x ≤ Lp.const 2 μ (a/(1+M)) := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [event_ae hB.compl x,Lp.coeFn_const 2 μ (a/(1+M))] with ω e u
    rw [e,u,Function.const_apply]
    by_cases hw : ω ∈ B
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hw)]
      exact div_nonneg ha hp'.le
    · rw [indicator_of_mem (mem_compl hw)]
      exact (le_abs_self _).trans ((le_div_iff₀' hp').mpr (out _ hw))
  have ec : Lp.const 2 μ (M * (a / (1 + M))) ≤ Lp.const 2 μ a := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_const 2 μ (M * (a/(1+M))),Lp.coeFn_const 2 μ a] with ω e u
    rw [e,u,Function.const_apply,Function.const_apply,← mul_div_assoc]
    exact (div_le_iff₀ hp').mpr (by nlinarith)
  have ea : 0 ≤ Lp.const 2 μ a := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_const 2 μ a] with ω hu
    exact ha.trans hu.ge
  refine peak_le (add_nonneg (peak_nonneg _ _) ea) fun i hi => ?_
  have el := h.mono i eb
  rw [mass] at el
  calc
    _ = A i (onEvent hB x) + A i (onEvent hB.compl x) := by
      rw [← map_add,add_comm,split_event]
    _ ≤ _ := add_le_add (le_peak (fun i => A i (onEvent hB x)) hi) (el.trans ec)

end Averages

end QINilpotent.PaperI.Transfer
