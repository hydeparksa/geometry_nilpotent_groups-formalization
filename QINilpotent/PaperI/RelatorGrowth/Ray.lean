module

public import QINilpotent.PaperI.RelatorGrowth.Extent

/-! The power saved by a cubic relator in the next term of the lower central series. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L} [FiniteDimensional ℝ L]

include P in
theorem cubic_power {w : G → ℝ≥0∞ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : WordPower w a)
    (j : ℕ) {S : Set L} (hS : IsCompact S) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ v ∈ S, v ∈ series C j → ∀ r : ℝ, 1 ≤ r →
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (e.exp (r^3 • v)) p ≤ K p * r^(3*a/(j+1 : ℝ)) := by
  obtain ⟨B,hB,b⟩ := extent_ray P j hS
  obtain ⟨K,hK,k⟩ := word_extent P ha h
  refine ⟨_,hK.scale (by positivity : 0 ≤ B^a),fun v hv h r hr p hp ht => ?_⟩
  let t := r^(3/(j+1 : ℝ))
  have hr' := zero_lt_one.trans_le hr
  have ht' : 1 ≤ t := Real.one_le_rpow hr (by positivity)
  have he : t^(j+1) = r^3 := by
    dsimp only [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hr'.le,Nat.cast_succ,div_mul_cancel₀ _ (by positivity)]
    norm_num
  have he' : t^a = r^(3*a/(j+1 : ℝ)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hr'.le,div_mul_eq_mul_div]
  rw [← he,← he',mul_comm _ (K p),mul_assoc,← Real.mul_rpow hB.le (by linarith : 0 ≤ t)]
  exact (k _ _ hp ht).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (add_nonneg (extent_nonneg P _) zero_le_one) (b t ht' v hv h) ha) (hK.nonneg _))

end QINilpotent.PaperI.Geometry
