module

public import QINilpotent.PaperI.ListSquare.Convolution

/-! The forward and backward geometric estimates used in returning to the action. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B C : ℕ → Ω → ℝ} {U V : Ω → ℝ} {p : ℝ≥0∞}

variable [IsProbabilityMeasure μ] {ρ : ℝ} {w : ℕ → ℝ}

theorem BoundedSeq.summable (h : BoundedSeq μ B) (hρ : 0 ≤ ρ) (hr : ρ < 1) (n : ℕ) :
    ∀ᵐ ω ∂μ, Summable (fun d : ℕ => ρ^d * |B (n+d) ω|) := by
  obtain ⟨K,hK,b⟩ := h.bound
  exact (weighted_series (B := fun d => B (n+d)) (summable_geometric_of_lt_one hρ hr)
    (fun d => pow_nonneg hρ d) hK (fun d => h.all _) (fun d => b _)).1

theorem BoundedSeq.geometric (h : BoundedSeq μ B) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    BoundedSeq μ (fun n ω => ∑' d : ℕ, ρ^d * |B (n+d) ω|) := by
  obtain ⟨K,hK,b⟩ := h.bound
  have sw := summable_geometric_of_lt_one hρ hr
  have pos (d : ℕ) := pow_nonneg hρ d
  have E (n : ℕ) := weighted_series (B := fun d => B (n+d)) sw pos hK
    (fun d => h.all _) (fun d => b _)
  exact ⟨fun n => (E n).2.1,_,hK.scale (tsum_nonneg pos),fun n => (E n).2.2⟩

theorem Square.summable (h : Square μ B) (hρ : 0 ≤ ρ) (hr : ρ < 1) (n : ℕ) :
    ∀ᵐ ω ∂μ, Summable (fun d : ℕ => ρ^d * |B (n+d) ω|) :=
  h.bounded.summable hρ hr n

theorem Square.geometric (h : Square μ B) (hρ : 0 ≤ ρ) (hr : ρ < 1) :
    Square μ (fun n ω => ∑' d : ℕ, ρ^d * |B (n+d) ω|) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  have sw := summable_geometric_of_lt_one hρ hr
  refine ⟨(h.bounded.geometric hρ hr).all,_,hU.scale (∑' d : ℕ, ρ^d),fun s => ?_⟩
  filter_upwards [ae_all_iff.mpr b,ae_all_iff.mpr (h.summable hρ hr)] with ω hb he
  refine infinite_mix (a := fun d n => B (n+d) ω) s (fun d => pow_nonneg hρ d) sw ?_ he
  intro d
  have hd : Function.Injective (fun n : ℕ => n+d) := fun _ _ => Nat.add_right_cancel
  simpa only [Finset.sum_image hd.injOn] using hb (s.image (fun n => n+d))

omit [IsProbabilityMeasure μ] in
theorem Square.past (h : Square μ B) (hw : Summable w) (pos : ∀ n, 0 ≤ w n) :
    Square μ (fun n ω => ∑ d ∈ Finset.range (n+1), w d * |B (n-d) ω|) := by
  obtain ⟨U,hU,b⟩ := h.majorant
  refine ⟨fun n => HasMoments.sum _ (fun d _ _ ht =>
    (h.abs.all (n-d) _ ht).const_smul (w d)),_,hU.scale (∑' d, w d),fun s => ?_⟩
  filter_upwards [ae_all_iff.mpr b] with ω hb
  let a (d n : ℕ) := if d ≤ n then B (n-d) ω else 0
  have bound (d : ℕ) : ∑ n ∈ s, a d n ^ 2 ≤ U ω ^ 2 := by
    let t := s.filter (d ≤ ·)
    have hi : Set.InjOn (fun n => n-d) (↑t : Set ℕ) := by
      intro n hn k hk he
      have := (Finset.mem_filter.mp hn).2
      have := (Finset.mem_filter.mp hk).2
      dsimp at he
      omega
    have e := hb (t.image (fun n => n-d))
    rw [Finset.sum_image hi] at e
    simpa [a,t,Finset.sum_filter,ite_pow] using e
  let t := Finset.range (s.sup id + 1)
  have he (n : ℕ) (hn : n ∈ s) : (∑ d ∈ Finset.range (n+1), w d * |B (n-d) ω|) =
      ∑ d ∈ t, w d * |a d n| := by
    have hn' : n ≤ s.sup id := Finset.le_sup (f := id) hn
    rw [← show t.filter (· ≤ n) = Finset.range (n+1) by
      ext k
      simp only [t,Finset.mem_filter,Finset.mem_range]
      omega,Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : d ≤ n <;> simp [h,a]
  rw [Finset.sum_congr rfl (fun n hn => congrArg (· ^ 2) (he n hn))]
  apply (finite_mix s t pos bound).trans
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun d _ => pos d)
    (hw.sum_le_tsum t (fun d _ => pos d)) _) (sq_nonneg _)

end QINilpotent.PaperI.Scaling
