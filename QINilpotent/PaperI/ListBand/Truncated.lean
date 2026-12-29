module

public import QINilpotent.PaperI.ListBand.Positive

/-! The adjoint maximal estimate gives the restricted square bound for
truncation inside a transfer, eq:trunc in Paper I §4. -/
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

theorem truncate_pairing (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫)
    (s : Finset ℤ) (u v : ℤ → Hilbert μ) :
    (∑ i ∈ s, ⟪T i (∑ j ∈ headSet s i, u j),v i⟫) ≤
      ‖∑ j ∈ s, |u j|‖ * ‖peak s (fun j => |∑ i ∈ Shape.tail s j, U i (v i)|)‖ := by
  let z := peak s (fun j => |∑ i ∈ Shape.tail s j, U i (v i)|)
  calc
    _ = ∑ j ∈ s, ⟪u j,∑ i ∈ Shape.tail s j, U i (v i)⟫ := by
      simp only [adj,sum_inner,inner_sum]
      simp only [headSet,Shape.tail,Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ ⟪∑ j ∈ s, |u j|,z⟫ := by
      rw [sum_inner]
      exact Finset.sum_le_sum fun j hj => (inner_abs _ _).trans
        (inner_mono (abs_nonneg _) (le_peak (fun j => |∑ i ∈ Shape.tail s j, U i (v i)|) hj))
    _ ≤ _ := real_inner_le_norm _ _

theorem truncate_two (h : Averages A M C d) (ha : Almost U R ρ)
    (ht : Approx U A R ρ) (hr : 0 ≤ ρ) (hd : ρ < 1) (hR : 0 ≤ R)
    (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    (∑ i ∈ s, ‖T i (∑ j ∈ headSet s i, u j)‖ ^ 2) ≤
      cotlarCost C R ρ ^ 2 * ‖∑ j ∈ s, |u j|‖ ^ 2 := by
  let v i := T i (∑ j ∈ headSet s i, u j)
  let L := ∑ i ∈ s, ‖v i‖ ^ 2
  have b := truncate_pairing adj s u v
  change (∑ i ∈ s, ⟪v i,v i⟫) ≤ _ at b
  simp_rw [real_inner_self_eq_norm_sq] at b
  have ee := h.cotlar ha ht hr hd hR s v
  rw [Shape.scalar_max_integral] at ee
  have nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with he|hl
  · exact he.ge.trans (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ hl
  change L * L ≤ _
  rw [← pow_two,mul_comm (cotlarCost _ _ _ ^ 2),mul_assoc]
  apply (pow_le_pow_left₀ nn b 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ee (sq_nonneg _)

theorem Restricted.truncated (h : Averages A M C d) (ha : Almost U R ρ)
    (ht : Approx U A R ρ) (hr : 0 ≤ ρ) (hd : ρ < 1) (hR : 0 ≤ R)
    (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    Restricted Shape.square s T (fun i => ∑ j ∈ headSet s i, u j)
      (∑ j ∈ s, |u j|) (cotlarCost C R ρ) := by
  intro B hB
  rw [Shape.max_square_integral,← norm_event_sq hB]
  simp only [map_sum (onEvent hB),← event_abs]
  exact truncate_two h ha ht hr hd hR adj s (fun j => onEvent hB (u j))

end QINilpotent.PaperI.Transfer
