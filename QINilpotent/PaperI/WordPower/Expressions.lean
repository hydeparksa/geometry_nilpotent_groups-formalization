module

public import QINilpotent.PaperI.ForwardConjugation.Actual

/-! The powers on horizontal rays control a fixed word throughout a neighbourhood. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) {a b : ℝ}

namespace Split

def WordEstimate (P : Split C) (w : G → ℝ≥0∞ → ℝ) (f : ℝ × L → L) (z : L) (a : ℝ) :=
  ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ᶠ u in 𝓝 z, ∀ n : ℕ,
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w (P.atScale n (f (dy n,u))) p ≤ K p * radius n ^ a

theorem radius_one (n : ℕ) : 1 ≤ radius n := by
  rw [radius_eq]; exact one_le_pow₀ (by norm_num)

omit [FiniteDimensional ℝ L] in
theorem WordEstimate.raise {P : Split C} {f : ℝ × L → L} {z : L}
    (h : WordEstimate P w f z a) (le : a ≤ b) : WordEstimate P w f z b := by
  obtain ⟨K,hK,hh⟩ := h
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with u hu n p hp ht
  exact (hu n p hp ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (radius_one n) le) (hK.nonneg p))

theorem estimate_ray {x : L} {u : L → ℝ} (hu : PolynomialMap u)
    (hx : RayPower e w (P.pr 0 x) a) (z : L) :
    WordEstimate P w (fun p => u p.2 • P.pr 0 x) z a := by
  obtain ⟨K,hK,h⟩ := hx
  let M := |u z| + 1
  have hm : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have he : |u z| < M := lt_add_one _
  refine ⟨_,hK.scale (Real.rpow_nonneg (by linarith : 0 ≤ M) a),?_⟩
  filter_upwards [(hu.continuous.abs.tendsto z).eventually (gt_mem_nhds he)] with y hy n p hp ht
  have hpos := radius_pos n
  have hh := h _ (one_le_mul_of_one_le_of_one_le hm (radius_one n)) (u y * radius n)
    (by rw [abs_mul,abs_of_pos hpos]; exact mul_le_mul_of_nonneg_right (le_of_lt hy) hpos.le)
    p hp ht
  rw [Real.mul_rpow (by linarith) hpos.le,← mul_assoc,mul_comm (K p)] at hh
  rw [atScale,Cocycle.arg,map_smul,P.dil_pr,zero_add,pow_one,dy,inv_inv,smul_smul]
  exact hh

end Split

end QINilpotent.PaperI.Scaling
