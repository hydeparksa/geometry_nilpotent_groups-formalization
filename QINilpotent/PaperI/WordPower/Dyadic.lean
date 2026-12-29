module

public import QINilpotent.PaperI.WordPower.Local

/-! Fixed roots carry the local estimate to large word balls. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) {a b : ℝ}

include l in
omit [IsTopologicalGroup G] [TopologicalSpace G] in
theorem Length.pow (g : G) (n : ℕ) {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞) :
    w (g^n) p ≤ n * w g p := by
  induction n with
  | zero => rw [pow_zero,l.one _ hp ht,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (l.mul (Subgroup.mem_top _) (Subgroup.mem_top _) p hp ht).trans (add_le_add ih le_rfl)

namespace Split
variable {K : ℝ≥0∞ → ℝ} (hK : Allowance K)
    (loc : ∀ᶠ z : ℕ × L in atTop ×ˢ 𝓝 0, ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
        w (P.atScale z.1 z.2) p ≤ K p * radius z.1 ^ a)

include l hK loc

theorem estimate_dyadic {B : Set G} (hB : IsCompact B) :
    ∃ J : ℝ≥0∞ → ℝ, Allowance J ∧ ∀ᶠ n : ℕ in atTop,
      ∀ g ∈ B^(2^n), ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w g p ≤ J p * radius n ^ a := by
  obtain ⟨R,hR⟩ := P.ball_bound hB
  obtain ⟨s,hs,t,ht,he⟩ := Filter.mem_prod_iff.mp loc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨d,hd⟩ := exists_nat_gt (max 0 (R/ε))
  have hd' : 0 < (d:ℝ) := (le_max_left _ _).trans_lt hd
  have hr : R < d * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hd)
  refine ⟨_,hK.scale hd'.le,?_⟩
  filter_upwards [hs] with n hn g hg p hp ht
  let y := (d:ℝ)⁻¹ • P.normal n g
  have hy : y ∈ t := by
    apply hball
    rw [Metric.mem_ball,dist_zero_right]
    change ‖(d:ℝ)⁻¹ • P.normal n g‖ < _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd'),inv_mul_lt_iff₀ hd']
    exact (hR _ _ hg).trans_lt hr
  have eq : P.atScale n y ^ d = g := by
    unfold y
    rw [atScale,Cocycle.arg,e.nat_pow,map_smul (P.dil _),smul_inv_smul₀ hd'.ne']
    exact P.atScale_normal n g
  rw [← eq,mul_assoc]
  exact (l.pow _ d hp ht).trans
    (mul_le_mul_of_nonneg_left (he (a := (n,y)) ⟨hn,hy⟩ p hp ht) hd'.le)

end Split

end QINilpotent.PaperI.Scaling
