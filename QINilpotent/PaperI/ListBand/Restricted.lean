module

public import QINilpotent.PaperI.ListBand.Vector

/-! The three L² inputs for transfer. All hold after restriction to an arbitrary event. -/
@[expose] public section
namespace QINilpotent.PaperI.Transfer
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Scaling

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Hilbert μ} {u v : ℤ → Hilbert μ} {s : Finset ℤ}
variable {ρ C M R : ℝ} {d : ℤ}
    {T U A : ℤ → Hilbert μ →L[ℝ] Hilbert μ}

namespace Restricted

theorem diagonal (h : ∀ i x, ‖T i x‖ ≤ M * ‖x‖) (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    Restricted Shape.square s T u (Shape.vector s u) M := by
  intro B hB
  rw [Shape.max_square_integral,Shape.vector_event hB,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _ _) _

theorem analysis (h : Almost U C ρ) (hc : 0 ≤ C) (hr : 0 ≤ ρ) (hd : ρ < 1)
    (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫) (s : Finset ℤ) (x : Hilbert μ) :
    Restricted Shape.square s T (fun _ => x) |x| (Real.sqrt (C * total ρ)) := by
  intro B hB
  have e : (∫ ω in B, |x| ω ^ 2 ∂μ) = ‖onEvent hB x‖ ^ 2 := by
    rw [norm_event_sq]
    apply integral_congr_ae
    filter_upwards [(Lp.coeFn_abs x).filter_mono (ae_mono Measure.restrict_le_self)] with ω he
    rw [he,sq_abs]
  rw [Shape.max_square_integral,e,Real.sq_sqrt (mul_nonneg hc (total_nonneg hd))]
  exact h.analysis hc hr hd adj _ _

theorem synthesis (h : Averages A M C d) (ha : Almost T R ρ)
    (ht : Approx T A R ρ) (hr : 0 ≤ ρ) (hd : ρ < 1) (hR : 0 ≤ R)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    Restricted Shape.scalar s T u (Shape.vector s u) (cotlarCost C R ρ) := by
  intro B hB
  rw [Shape.vector_event hB]
  exact h.cotlar ha ht hr hd hR _ _

end Restricted

end QINilpotent.PaperI.Transfer
