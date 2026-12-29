module

public import QINilpotent.PaperI.ScaleTheorem.Additive

/-! The uniform sublinear estimate is invariant under linear maps and finite sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {Ω G M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [NormedAddCommGroup M] [NormedSpace ℝ M]
    {B : Set G} {p : ℝ≥0∞}

theorem Small.image {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u : G → Ω → M} (h : Small B (fun g => lpNorm (u g) p μ)) (m : ∀ g, HasMoments μ (u g))
    (ht : p ≠ ∞) (A : M →L[ℝ] N) : Small B (fun g => lpNorm (fun ω => A (u g ω)) p μ) := by
  intro ε he
  have pos : 0 < ε / (‖A‖ + 1) := by positivity
  filter_upwards [h _ pos] with n hn g hg
  refine (lp_clm (m g) A ht).trans ?_
  have hi := mul_le_mul_of_nonneg_left (hn g hg) (norm_nonneg A)
  refine hi.trans ?_
  calc
    _ ≤ (‖A‖ + 1) * (ε / (‖A‖ + 1) * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : ‖A‖ + 1 ≠ 0)]

omit [NormedSpace ℝ M] in
theorem Small.sum {ι : Type*} {u : ι → G → Ω → M} (s : Finset ι)
    (h : ∀ i, Small B (fun g => lpNorm (u i g) p μ)) (m : ∀ i g, HasMoments μ (u i g))
    (hp : 1 ≤ p) (ht : p ≠ ∞) :
    Small B (fun g => lpNorm (fun ω => ∑ i ∈ s, u i g ω) p μ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε he
    apply Eventually.of_forall
    intro n g _
    simp only [Finset.sum_empty]
    change lpNorm (0 : Ω → M) p μ ≤ _
    rw [lpNorm_zero]
    positivity
  | insert i s hi ih =>
    intro ε he
    filter_upwards [h i _ (half_pos he),ih _ (half_pos he)] with n hn hk g hg
    simp only [Finset.sum_insert hi]
    have w := add_le_add (hn g hg) (hk g hg)
    exact (lpNorm_add_le ((m i g) p ht) hp).trans (w.trans (by linarith))

end QINilpotent.PaperI.Scaling
