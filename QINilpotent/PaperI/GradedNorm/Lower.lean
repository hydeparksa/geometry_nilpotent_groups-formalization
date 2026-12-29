module

public import QINilpotent.PaperI.GradedNorm.Upper

/-! A word path of linearly controlled length reaches each given logarithm. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

open Scaling
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c}
    (P : Split C)
variable {B : Set G} {r : ℝ}

theorem round_radius (N : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ∃ n ≥ N, t < radius n ∧ radius n ≤ (radius N * 2) * t := by
  obtain ⟨i,hi,hj⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ) < 2)
  refine ⟨N+(i+1),by omega,?_,?_⟩
  · rw [radius_eq]
    exact hj.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [radius_eq,radius_eq,pow_add,pow_succ',← mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem extent_lower (hb : B ∈ 𝓝 (1 : G)) :
    ∃ A : ℝ, 0 < A ∧ ∀ g : G, ∃ n : ℕ, g ∈ B^n ∧ (n : ℝ)+1 ≤ A * (extent P g+1) := by
  obtain ⟨k,hk⟩ := P.short hb 0
  obtain ⟨s,hs,t,ht,he⟩ := Filter.mem_prod_iff.mp hk
  obtain ⟨r,hr,hh⟩ := gauge_nhds P ht
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp hs
  have hp := radius_pos N
  let a := max 1 r⁻¹
  have ha : 1 ≤ a := le_max_left _ _
  refine ⟨k * ((radius N * 2) * a) + 1,by positivity,fun g => ?_⟩
  have hx : 1 ≤ extent P g + 1 := le_add_of_nonneg_left (extent_nonneg _ _)
  obtain ⟨n,hn,hu,hl⟩ := round_radius N (one_le_mul_of_one_le_of_one_le ha hx)
  have hy : gauge P (P.normal n g) < r := by
    rw [gauge_normal,dy,inv_mul_lt_iff₀ (radius_pos n),mul_comm]
    apply (inv_mul_lt_iff₀ hr).mp
    exact (mul_le_mul (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
      (extent_nonneg P g) (zero_le_one.trans ha)).trans_lt hu
  have mem : P.atScale n (P.normal n g) ∈ B^(k*2^n) := he
    (show (n,P.normal n g) ∈ s ×ˢ t from ⟨hN n hn,hh _ hy⟩)
  rw [P.atScale_normal] at mem
  refine ⟨k*2^n,mem,?_⟩
  rw [Nat.cast_mul,add_mul,one_mul,mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)) hx
  rwa [mul_assoc (radius N * 2)]

end QINilpotent.PaperI.Geometry
