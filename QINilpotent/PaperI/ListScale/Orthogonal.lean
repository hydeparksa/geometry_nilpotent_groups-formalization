module

public import QINilpotent.PaperI.ListScale.Decay

/-! L² bounds for synthesis and analysis by almost orthogonality. -/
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

theorem schur_pair (hr : 0 ≤ ρ) (h : ρ < 1) (s : Finset ℤ) (a : ℤ → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, decay ρ i j * a i * a j) ≤ total ρ * ∑ i ∈ s, a i ^ 2 := by
  have col := schur_column hr h s a
  have row : (∑ i ∈ s, ∑ j ∈ s, decay ρ i j * a i ^ 2) ≤ total ρ * ∑ i ∈ s, a i ^ 2 := by
    rw [Finset.sum_comm]
    simpa only [decay_symm ρ] using col
  have e : (∑ i ∈ s, ∑ j ∈ s, decay ρ i j * a i * a j) ≤
      ∑ i ∈ s, ∑ j ∈ s,
        (decay ρ i j * a j ^ 2 + decay ρ i j * a i ^ 2) / 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have d := mul_nonneg (decay_nonneg hr i j) (sq_nonneg (a i - a j))
    nlinarith
  simp only [← Finset.sum_div,Finset.sum_add_distrib] at e
  linarith

def Almost (T : ℤ → Hilbert μ →L[ℝ] Hilbert μ) (C ρ : ℝ) : Prop :=
  ∀ {i j : ℤ}, i ≤ j → ∀ x y, |⟪T i x,T j y⟫| ≤ C * decay ρ i j * ‖x‖ * ‖y‖

theorem Almost.full (h : Almost T C ρ) (i j : ℤ) (x y : Hilbert μ) :
    |⟪T i x,T j y⟫| ≤ C * decay ρ i j * ‖x‖ * ‖y‖ := by
  rcases le_total i j with ij|ji
  · exact h ij x y
  · rw [real_inner_comm,decay_symm,mul_right_comm]
    exact h ji y x

theorem Almost.synthesis (h : Almost T C ρ) (hc : 0 ≤ C) (hr : 0 ≤ ρ) (hd : ρ < 1)
    (s : Finset ℤ) (u : ℤ → Hilbert μ) :
    ‖∑ i ∈ s, T i (u i)‖ ^ 2 ≤ C * total ρ * ∑ i ∈ s, ‖u i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (schur_pair hr hd s fun i => ‖u i‖) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [inner_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
  simp only [← mul_assoc]
  exact h.full _ _ _ _

theorem Almost.analysis (h : Almost U C ρ) (hc : 0 ≤ C) (hr : 0 ≤ ρ) (hd : ρ < 1)
    (adj : ∀ i x y, ⟪T i x,y⟫ = ⟪x,U i y⟫) (s : Finset ℤ) (x : Hilbert μ) :
    (∑ i ∈ s, ‖T i x‖ ^ 2) ≤ C * total ρ * ‖x‖ ^ 2 := by
  let L := ∑ i ∈ s, ‖T i x‖ ^ 2
  have le : L ≤ ‖x‖ * ‖∑ i ∈ s, U i (T i x)‖ := by
    apply le_trans _ (real_inner_le_norm x _)
    rw [inner_sum]
    exact Finset.sum_le_sum fun i _ => by rw [← adj,real_inner_self_eq_norm_sq]
  have nn : 0 ≤ L := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases nn.eq_or_lt with he|hl
  · exact he.ge.trans (mul_nonneg (mul_nonneg hc (total_nonneg hd)) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ hl
  change L * L ≤ _
  rw [← pow_two,mul_right_comm,mul_comm _ (‖x‖ ^ 2)]
  apply (pow_le_pow_left₀ nn le 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (h.synthesis hc hr hd s fun i => T i x) (sq_nonneg _)

end QINilpotent.PaperI.Transfer
