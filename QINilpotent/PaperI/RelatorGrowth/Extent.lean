module

public import QINilpotent.PaperI.IntrinsicGrowth.Theorem
public import QINilpotent.PaperI.CubicRelation.Theorem
public import QINilpotent.PaperI.GradedNorm.Lower

/-! The intrinsic length of a ray starting in the term of weight j+1 grows like the (j+1)-st root, uniformly on compact sets. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L} [FiniteDimensional ℝ L]

theorem extent_ray (j : ℕ) {S : Set L} (hS : IsCompact S) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → ∀ v ∈ S, v ∈ series C j →
      extent P (e.exp (t^(j+1) • v)) + 1 ≤ B * t := by
  obtain ⟨A,hA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hS).exists_bound_of_continuousOn
    ((gauge_cont P).comp (rise_continuous P j)).continuousOn
  refine ⟨|A| + 1,by positivity,fun t ht v hv h => ?_⟩
  have ht' := zero_lt_one.trans_le ht
  have h₀ : gauge P (rise P j t⁻¹ v) ≤ |A| := by
    have h₁ := hA (t⁻¹,v) ⟨⟨by positivity,inv_le_one_of_one_le₀ ht⟩,hv⟩
    exact (le_abs_self _).trans (h₁.trans (le_abs_self _))
  rw [rise_eq P h (inv_ne_zero ht'.ne'),inv_inv,gauge_dil P (by positivity),
    inv_mul_le_iff₀ ht',mul_comm] at h₀
  rw [extent,Homeomorph.symm_apply_apply,add_mul,one_mul]
  exact add_le_add h₀ ht

theorem word_extent {w : G → ℝ≥0∞ → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : WordPower w a) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ g p, 2 ≤ p → p ≠ ∞ →
      w g p ≤ K p * (extent P g + 1)^a := by
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  obtain ⟨B,hB,b⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨K,hK,k⟩ := h B hB
  obtain ⟨A,hA,g⟩ := extent_lower P b
  refine ⟨_,hK.scale (by positivity : 0 ≤ A^a),fun x p hp ht => ?_⟩
  obtain ⟨n,hn,le⟩ := g x
  have hb : x ∈ B^(n+1) := Set.pow_subset_pow_right (mem_of_mem_nhds b) (Nat.le_succ _) hn
  refine (k _ (Nat.succ_pos _) _ hb p hp ht).trans ?_
  rw [mul_comm _ (K p),mul_assoc,← Real.mul_rpow hA.le (by linarith [extent_nonneg P x])]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (by simpa only [Nat.cast_succ] using le) ha) (hK.nonneg _)

end QINilpotent.PaperI.Geometry
