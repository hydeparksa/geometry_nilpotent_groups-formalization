module

public import QINilpotent.PaperI.JointWords.Local
public import QINilpotent.PaperI.WordPower.Balls

/-! Pass to arbitrary compact word balls, first by taking a fixed root, then by shifting the scale. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]
    {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w) (raw : ∀ X : L, Ray e w X)

open Scaling.Split

def Growth {G : Type*} [Group G] [TopologicalSpace G] (w : G → ℝ≥0∞ → ℝ) :=
  ∀ B : Set G, IsCompact B → ∃ A, ScaleCost A ∧ ∀ n : ℕ, ∀ g ∈ B^(2^n),
    ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w g p ≤ (2:ℝ)^((n:ℝ)/3) * A n p

include P l raw

theorem estimate_dyadic {B : Set G} (hB : IsCompact B) :
    ∃ J, ScaleCost J ∧ ∀ᶠ n : ℕ in atTop, ∀ g ∈ B^(2^n),
      ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ → w g p ≤ (2:ℝ)^((n:ℝ)/3) * J n p := by
  obtain ⟨A,hA,loc⟩ := estimate_local P l raw
  obtain ⟨R,hR⟩ := P.ball_bound hB
  obtain ⟨s,hs,t,ht,he⟩ := Filter.mem_prod_iff.mp loc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨d,hd⟩ := exists_nat_gt (max 0 (R/ε))
  have hd' : 0 < (d:ℝ) := (le_max_left _ _).trans_lt hd
  have hr : R < d * ε := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hd)
  refine ⟨_,hA.scale hd'.le,?_⟩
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
  rw [← eq,mul_left_comm _ (d:ℝ)]
  exact (l.pow _ d hp ht).trans
    (mul_le_mul_of_nonneg_left (he (a := (n,y)) ⟨hn,hy⟩ p hp ht) hd'.le)


theorem word_growth : Growth w := by
  intro B hB
  obtain ⟨A,hA,hh⟩ := estimate_dyadic P l raw (hB.insert (1:G))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  have hi : Function.Injective (fun n : ℕ => n + N) := fun _ _ h => Nat.add_right_cancel h
  refine ⟨_,(hA.injective hi).scale (by positivity : 0 ≤ (2:ℝ)^((N:ℝ)/3)),
    fun n g hg p hp ht => ?_⟩
  have h := hN (n+N) (by omega) g (Set.pow_subset_pow (subset_insert _ _)
    (mem_insert _ _) (Nat.pow_le_pow_right (by decide) (by omega)) hg) p hp ht
  rwa [Nat.cast_add,add_div,Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_assoc] at h

end QINilpotent.PaperI.OneThird
