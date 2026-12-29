module

public import QINilpotent.PaperI.JointGrowth.Series

/-! Vanishing at the critical exponent on arbitrary radii follows from the dyadic bound by padding with identities. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {G : Type*} [Group G] [TopologicalSpace G]
    {w z : G → ℝ≥0∞ → ℝ} {B : Set G} {p : ℝ≥0∞}

def Little (B : Set G) (f : G → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ g ∈ B^n, f g ≤ ε * (n:ℝ)^(1/3:ℝ)

theorem Growth.little (h : Growth w) (hB : IsCompact B) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    Little B (fun g => w g p) := by
  intro ε he
  obtain ⟨A,hA,hb⟩ := h _ (hB.insert (1:G))
  have hs : 0 < (2:ℝ)^(1/3:ℝ) := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hA.limit hp ht).eventually
    (gt_mem_nhds (div_pos he hs)))
  filter_upwards [eventually_ge_atTop (2^N : ℕ)] with n hn g hg
  have hn' : 1 ≤ n := (Nat.one_le_pow _ _ (by decide : 0 < (2:ℕ))).trans hn
  obtain ⟨i,hi,hl⟩ := exists_nat_pow_near hn' (by decide : 1 < (2:ℕ))
  have hi' := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hn.trans hl.le)
  have hc : A (i+1) p ≤ ε / (2:ℝ)^(1/3:ℝ) := (hN _ hi').le
  have hd : (2:ℝ)^i ≤ n := by exact_mod_cast hi
  have hm := Real.rpow_le_rpow (by positivity) hd (by norm_num : (0:ℝ) ≤ 1/3)
  refine (hb (i+1) g (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) hl.le hg)
    p hp ht).trans ?_
  rw [Nat.cast_add,Nat.cast_one,add_div,Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_assoc]
  have hk : (2:ℝ)^(1/3:ℝ) * A (i+1) p ≤ ε := by
    rw [mul_comm]; exact (le_div_iff₀ hs).mp hc
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div] at hm
  rw [mul_comm ε]
  exact mul_le_mul hm hk (mul_nonneg hs.le (hA.nonneg _ _)) (by positivity)

omit [TopologicalSpace G] in
theorem Little.mono {f g : G → ℝ} (h : Little B f) (le : ∀ a, g a ≤ f a) : Little B g := by
  intro ε he
  filter_upwards [h ε he] with n hn x hx
  exact (le x).trans (hn x hx)

end QINilpotent.PaperI.OneThird
