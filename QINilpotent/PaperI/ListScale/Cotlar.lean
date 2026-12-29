module

public import QINilpotent.PaperI.ListScale.Truncate

/-! Uniform L² control of all the adjoint tails by comparison with the
positive maximal operator and a square-summable error. -/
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

noncomputable def cotlarCost (C R ρ : ℝ) :=
  Real.sqrt (2 * (2*C)^2 * (R * total ρ) + 2 * (R * total ρ)^2)

theorem Averages.peak_bound (h : Averages A M C d) (s : Finset ℤ)
    (u : ℤ → Hilbert μ) (x : Hilbert μ) :
    ‖peak s (fun i => |u i|)‖ ≤ 2 * C * ‖x‖ + ‖peak s (fun i => |u i - A i x|)‖ := by
  have b : peak s (fun i => |u i|) ≤ peak s (fun i => A i |x|) +
      peak s (fun i => |u i - A i x|) := by
    refine peak_le (add_nonneg (peak_nonneg _ _) (peak_nonneg _ _)) fun i hi => ?_
    have e : |u i| ≤ |A i x| + |u i - A i x| := by
      simpa only [add_sub_cancel] using abs_add_le (A i x) (u i - A i x)
    exact e.trans (add_le_add ((h.modulus _ _).trans (le_peak (fun i => A i |x|) hi))
      (le_peak (fun i => |u i - A i x|) hi))
  apply (norm_mono (peak_nonneg _ _) b).trans
  exact (norm_add_le _ _).trans (add_le_add ((h.maximal _ _).trans
    (congrArg (2*C * ·) (norm_abs_eq x)).le) le_rfl)

theorem Averages.cotlar (h : Averages A M C d) (ha : Almost T R ρ)
    (ht : Approx T A R ρ) (hr : 0 ≤ ρ) (hd : ρ < 1) (hR : 0 ≤ R)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∫ ω, Shape.scalar.maximal s (fun i => T i (u i)) ω ^ 2 ∂μ) ≤
      cotlarCost C R ρ ^ 2 * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [Shape.scalar_max_integral]
  let x := ∑ i ∈ s, T i (u i)
  let w i := ∑ j ∈ Shape.tail s i, T j (u j)
  let z := peak s (fun i => |w i - A i x|)
  have ec : ‖z‖ ^ 2 ≤ (R * total ρ) ^ 2 * ∑ i ∈ s, ‖u i‖ ^ 2 := ht.error hr hd s u
  have ex : ‖x‖ ^ 2 ≤ R * total ρ * ∑ i ∈ s, ‖u i‖ ^ 2 := ha.synthesis hR hr hd s u
  have hC := h.enlarge
  have hs := total_nonneg hd
  apply (pow_le_pow_left₀ (norm_nonneg _) (h.peak_bound s w x) 2).trans
  have e : (2 * C * ‖x‖ + ‖z‖) ^ 2 ≤ 2 * (2*C)^2 * ‖x‖^2 + 2 * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (2*C*‖x‖ - ‖z‖)]
  apply e.trans
  rw [cotlarCost,Real.sq_sqrt (by positivity),add_mul,mul_assoc (2 * (2 * C) ^ 2),mul_assoc 2 ((R * total ρ)^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left ex (by positivity))
    (mul_le_mul_of_nonneg_left ec (by norm_num : (0 : ℝ) ≤ 2))

end QINilpotent.PaperI.Transfer
