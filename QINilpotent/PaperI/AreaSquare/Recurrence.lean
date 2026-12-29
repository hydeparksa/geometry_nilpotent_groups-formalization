module

public import QINilpotent.PaperI.AreaSquare.Delay

/-! Iterating a strictly contracting recurrence costs a summable geometric series. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}


variable {q : ℝ} {x y : ℕ → Hilbert μ}

theorem geometric_recursion {u v : ℕ → ℝ} (hq : 0 ≤ q) (e₀ : v 0 = u 0)
    (e : ∀ n, v (n+1) = u (n+1) + q * v n) (n : ℕ) :
    |v n| ≤ ∑ d ∈ Finset.range (n+1), q^d * |u (n-d)| := by
  induction n with
  | zero => simp [e₀]
  | succ n ih =>
    rw [e,Finset.sum_range_succ',pow_zero,one_mul,Nat.sub_zero,add_comm]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hq]
    refine add_le_add ((mul_le_mul_of_nonneg_left ih hq).trans ?_) le_rfl
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun d _ => by rw [pow_succ',Nat.succ_sub_succ_eq_sub,mul_assoc]

theorem Squares.recurrence (hq : 0 ≤ q) (hr : q < 1)
    (hx : Squares x) (e₀ : y 0 = x 0) (e : ∀ n, y (n+1) = x (n+1) + q • y n) :
    Squares y := by
  have hw := summable_geometric_of_lt_one hq hr
  have a (k : ℕ) : ∀ᵐ ω ∂μ, y (k+1) ω = x (k+1) ω + q * y k ω := by
    rw [e]
    filter_upwards [Lp.coeFn_add (x (k+1)) (q • y k), Lp.coeFn_smul q (y k)] with ω he hs
    rw [he,Pi.add_apply,hs]
    rfl
  refine (hx.raw.past hw (pow_nonneg hq)).of_le
    (fun _ => (Lp.memLp _).aestronglyMeasurable) fun n => ?_
  filter_upwards [ae_all_iff.mpr a] with ω hb
  exact (geometric_recursion (u := fun k => x k ω) (v := fun k => y k ω)
    hq (by rw [e₀]) hb n).trans (le_abs_self _)

theorem Squares.difference (hq : 0 ≤ q) (hr : q < 1)
    (h₀ : PolyMoments μ (x 0)) (h : Squares (fun n => x (n+1) - q • x n)) : Squares x :=
  Squares.recurrence hq hr (h.delay h₀) rfl (fun _ => (sub_add_cancel _ _).symm)

end QINilpotent.PaperI.Areas
