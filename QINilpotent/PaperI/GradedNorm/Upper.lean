module

public import QINilpotent.PaperI.GradedNorm.Balls
public import QINilpotent.PaperI.WordPower.Balls

/-! The graded norm of an unscaled logarithm is bounded linearly on word balls. -/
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

noncomputable def extent (g : G) := gauge P (e.exp.symm g)

theorem extent_nonneg (g : G) : 0 ≤ extent P g := gauge_nonneg _ _

theorem extent_one : extent P 1 = 0 := by
  rw [extent,e.exp.symm_apply_eq.mpr e.zero.symm,gauge_zero]

theorem extent_upper (hc : IsCompact B) (ho : 1 ∈ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, ∀ g ∈ B^n, extent P g ≤ A * n := by
  obtain ⟨K,hK,hh⟩ := P.compact_ball hc 1
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (gauge_cont P).continuousOn
  have hp := radius_pos 0
  refine ⟨max 1 R * (radius 0 * 2),by positivity,fun n g hg => ?_⟩
  rcases n.eq_zero_or_pos with h|h
  · subst n
    rw [pow_zero] at hg
    rw [show g = 1 from hg,extent_one,Nat.cast_zero,mul_zero]
  obtain ⟨i,_,hn,hi⟩ := dyadic_index 0 n h
  have hb := hR _ (hh i g (by rw [one_mul]; exact Set.pow_subset_pow_right ho hn hg))
  rw [Real.norm_of_nonneg (gauge_nonneg _ _),gauge_normal,dy,inv_mul_le_iff₀ (radius_pos i)] at hb
  rw [mul_assoc]
  exact hb.trans ((mul_comm _ _).le.trans
    (mul_le_mul (le_max_right _ _) hi (radius_pos _).le (by positivity)))

end QINilpotent.PaperI.Geometry
