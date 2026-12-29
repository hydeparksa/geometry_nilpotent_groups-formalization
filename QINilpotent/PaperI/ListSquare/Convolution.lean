module

public import QINilpotent.PaperI.ListSquare.Weights

/-! The elementary estimate for convolutions on the scale index. Each shifted
column may be restricted to part of its domain. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {ρ M : ℝ} {a : ℕ → ℕ → ℝ} {w : ℕ → ℝ}

theorem finite_mix (s t : Finset ℕ) (hw : ∀ d, 0 ≤ w d)
    (b : ∀ d, ∑ n ∈ s, a d n ^ 2 ≤ M ^ 2) :
    ∑ n ∈ s, (∑ d ∈ t, w d * |a d n|) ^ 2 ≤ ((∑ d ∈ t, w d) * M) ^ 2 := by
  calc
    _ ≤ ∑ n ∈ s, (∑ d ∈ t, w d) * ∑ d ∈ t, w d * a d n ^ 2 := by
      refine Finset.sum_le_sum fun n _ =>
        Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t (fun d _ => hw d)
          (fun d _ => mul_nonneg (hw d) (sq_nonneg _)) (fun d _ => ?_)
      rw [mul_pow,sq_abs,pow_two, mul_assoc]
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_comm,mul_pow,pow_two,mul_assoc]
      have nonneg := Finset.sum_nonneg (fun d (_ : d ∈ t) => hw d)
      apply mul_le_mul_of_nonneg_left _ nonneg
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (b d) (hw d)

theorem infinite_mix (s : Finset ℕ) (hw : ∀ d, 0 ≤ w d) (sw : Summable w)
    (b : ∀ d, ∑ n ∈ s, a d n ^ 2 ≤ M ^ 2)
    (con : ∀ n, Summable (fun d => w d * |a d n|)) :
    ∑ n ∈ s, (∑' d, w d * |a d n|) ^ 2 ≤ ((∑' d, w d) * M) ^ 2 := by
  have H := tendsto_finsetSum s fun n _ => (con n).hasSum.tendsto_sum_nat.pow 2
  exact le_of_tendsto_of_tendsto H ((sw.hasSum.tendsto_sum_nat.mul_const M).pow 2)
    (Eventually.of_forall fun i => finite_mix s (Finset.range i) hw b)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

theorem Square.reindex (h : Square μ B) {k : ℕ → ℕ} (hk : Function.Injective k) :
    Square μ (fun n => B (k n)) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨fun n => h.all _,U,hU,fun s => ?_⟩
  simpa only [Finset.sum_image hk.injOn] using b (s.image k)

theorem Square.forward (h : Square μ B) (d : ℕ) : Square μ (fun n => B (n+d)) :=
  h.reindex (fun _ _ => Nat.add_right_cancel)

theorem Square.backward (h : Square μ B) (d : ℕ) :
    Square μ (fun n ω => if d ≤ n then B (n-d) ω else 0) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨fun n => ?_,U,hU,fun s => ?_⟩
  · split_ifs
    · exact h.all _
    · exact fun _ _ => MemLp.zero
  let t := s.filter (d ≤ ·)
  have hi : Set.InjOn (fun n => n-d) (↑t : Set ℕ) := by
    intro n hn k hk he
    have := (Finset.mem_filter.mp hn).2
    have := (Finset.mem_filter.mp hk).2
    dsimp at he
    omega
  filter_upwards [b (t.image (fun n => n-d))] with ω hb
  rw [Finset.sum_image hi] at hb
  simp only [t,Finset.sum_filter] at hb
  simpa [ite_pow] using hb

end QINilpotent.PaperI.Scaling
