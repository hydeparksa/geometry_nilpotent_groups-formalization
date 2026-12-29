module

public import QINilpotent.PaperI.JointWords.Balls
public import QINilpotent.PaperI.JointScale.Sum

/-! The supremum lies outside the moment norm. Summability applies even when different group elements account for different moments. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {G : Type*} [Group G] [TopologicalSpace G]
    {w z : G → ℝ≥0∞ → ℝ} {B : Set G} {p : ℝ≥0∞}

noncomputable def normalised (B : Set G) (w : G → ℝ≥0∞ → ℝ) (j : ℕ) (p : ℝ≥0∞) : ℝ :=
  (2:ℝ)^(-((j:ℝ)/3)) * sSup ((fun g => w g p) '' B^(2^j))

theorem Growth.cost (h : Growth w) (pos : ∀ g p, 0 ≤ w g p) (hB : IsCompact B) :
    ScaleCost (normalised B w) := by
  obtain ⟨A,hA,hb⟩ := h B hB
  refine hA.mono (fun n p => mul_nonneg (by positivity) (Real.sSup_nonneg ?_))
    (fun n p hp ht => ?_)
  · rintro _ ⟨g,_,rfl⟩
    exact pos _ _
  · rw [normalised,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity)]
    exact Real.sSup_le (by rintro _ ⟨g,hg,rfl⟩; exact hb _ _ hg p hp ht)
      (mul_nonneg (by positivity) (hA.nonneg _ _))

theorem Growth.series (h : Growth w) (pos : ∀ g p, 0 ≤ w g p) (hB : IsCompact B) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      Summable (fun n => normalised B w n p ^ p.toReal) ∧
      (∑' n, normalised B w n p ^ p.toReal) ^ p.toReal⁻¹ ≤ K p :=
  (h.cost pos hB).bound

theorem Growth.mono (h : Growth w)
    (le : ∀ g, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → z g p ≤ w g p) : Growth z := by
  intro B hB
  obtain ⟨A,hA,hb⟩ := h B hB
  exact ⟨A,hA,fun n g hg p hp ht => (le g p hp ht).trans (hb n g hg p hp ht)⟩

theorem Growth.sum {ι : Type*} [Fintype ι] {f : ι → G → ℝ≥0∞ → ℝ}
    (h : ∀ i, Growth (f i)) : Growth (fun g p => ∑ i, f i g p) := by
  intro B hB
  choose A hA hb using fun i => h i B hB
  refine ⟨_,ScaleCost.sum Finset.univ (fun i _ => hA i),fun n g hg p hp ht => ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hb i n g hg p hp ht

end QINilpotent.PaperI.OneThird
