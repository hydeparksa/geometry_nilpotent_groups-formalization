module

public import QINilpotent.PaperI.NetReadings.Theorem
public import QINilpotent.PaperI.FlagInvariant.Conclusion

/-! The base range contains every required intrinsic ball. Work in the ambient chart with the compact image of the generating set. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) [FiniteDimensional ℝ L]

include P in
theorem base_power {B : Set G} (hB : IsCompact B) :
    ∃ k : ℕ, ∀ᶠ R : ℝ in atTop, ∀ n : ℕ, (n:ℝ) ≤ R^4 →
      ∀ g ∈ B^n, ‖e.exp.symm g‖ ≤ R^k := by
  obtain ⟨A,hA,h⟩ := extent_upper P (hB.insert (1:G)) (mem_insert _ _)
  obtain ⟨C,c⟩ := (gauge_compact P A).exists_bound_of_continuousOn
    (continuous_id' (X := L)).continuousOn
  have t := controlled_polynomial (Ω := Unit) (P.poly_dil
    (.linear (LinearMap.fst ℝ ℝ L)) (.linear (LinearMap.snd ℝ ℝ L)))
  obtain ⟨k,_,b⟩ := t.size
  have pow : Tendsto (fun R : ℝ => R^4) atTop atTop := tendsto_pow_atTop (by decide)
  refine ⟨4*k,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),pow.eventually (eventually_ge_atTop C),
    pow.eventually b] with R hR hC ht n hn g hg
  have he := h n g (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) le_rfl hg)
  let v := P.dil (R^4)⁻¹ (e.exp.symm g)
  have hv : gauge P v ≤ A := by
    dsimp only [v]
    rw [gauge_dil P (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
    exact he.trans (mul_le_mul_of_nonneg_left hn hA.le)
  have hh : ‖(R^4,v)‖ ≤ R^4 := by
    rw [Prod.norm_def,Real.norm_of_nonneg (by positivity)]
    exact max_le le_rfl ((c _ hv).trans hC)
  rw [pow_mul]
  have hb : ‖P.dil (R^4) v‖ ≤ (R^4)^k := ht () _ hh
  rwa [show P.dil (R^4) v = _ from P.cancel (by positivity) (e.exp.symm g)] at hb

end QINilpotent.PaperI.Geometry
