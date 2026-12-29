module

public import QINilpotent.PaperI.ScaleSmall.Interpolation

/-! From one sublinear moment and raw linear bounds to uniform sublinearity in all finite moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] {f : Ω → E}

variable {G : Type*} [Group G] {B : Set G} {w : G → Ω → E}

theorem Small.upgrade {k : ℕ} (hk : k ≠ 0)
    (ht : Small B (fun g => lpNorm (w g) 2 μ)) (h₂ : ∀ g, MemLp (w g) 2 μ)
    (hb : ∀ g, MemLp (w g) (2*k) μ) {M : ℝ} (hm : 0 < M)
    (raw : ∀ n : ℕ, ∀ g ∈ B^n, lpNorm (w g) (2*k) μ ≤ M*n) :
    Small B (fun g => lpNorm (w g) (↑(k+1 : ℕ)) μ) := by
  intro ε he
  filter_upwards [ht (ε^(k+1)/M^k) (by positivity)] with n hn g hg
  refine le_of_pow_le_pow_left₀ (by omega : k+1 ≠ 0) (by positivity : 0 ≤ ε * (n:ℝ)) ?_
  calc
    _ ≤ _ := interpolation hk (h₂ g) (hb g)
    _ ≤ ε^(k+1)/M^k*n * (M*n)^k :=
      mul_le_mul (hn g hg) (pow_le_pow_left₀ lpNorm_nonneg (raw n g hg) k)
        (pow_nonneg lpNorm_nonneg k) (by positivity)
    _ = _ := by
      rw [mul_pow,mul_pow,show (n:ℝ)^(k+1)=(n:ℝ)^k * n from pow_succ _ _]
      field_simp

theorem Small.all [IsProbabilityMeasure μ]
    (ht : Small B (fun g => lpNorm (w g) 2 μ))
    (hm : ∀ g, ∀ p : ENNReal, p ≠ ⊤ → MemLp (w g) p μ)
    (raw : ∀ k : ℕ, k ≠ 0 → ∃ M : ℝ, 0 < M ∧
      ∀ n : ℕ, ∀ g ∈ B^n, lpNorm (w g) (2*k) μ ≤ M*n)
    (p : ENNReal) (hp : p ≠ ⊤) : Small B (fun g => lpNorm (w g) p μ) := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt hp
  obtain ⟨M,hM,he⟩ := raw k (by intro h; simp [h] at hk)
  have hh := ht.upgrade (k := k) (by intro h; simp [h] at hk) (fun g => hm g _ (by simp))
    (fun g => hm g _ (by finiteness)) hM he
  intro ε hε
  filter_upwards [hh ε hε] with n hn g hg
  exact (mono (hk.le.trans (by exact_mod_cast Nat.le_succ k)) (hm g _ (by finiteness))).trans
    (hn g hg)

end QINilpotent.PaperI.Scaling
