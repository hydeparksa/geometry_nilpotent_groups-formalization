module

public import QINilpotent.PaperI.ScaleDyadic.Propagation

/-! A sublinear scalar error on word balls tends to zero locally uniformly on the moving rays. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise



theorem small_ray {Ω G L : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℝ L]
    [FiniteDimensional ℝ L] (e : ExpChart G L) {u : G → Ω → ℝ}
    (hu : ∀ g, HasMoments μ (u g)) (small : ∀ B : Set G, IsCompact B → ∀ p : ℝ≥0∞,
      1 ≤ p → p ≠ ∞ → Small B (fun g => lpNorm (u g) p μ)) (x : L) :
    MomentLimit μ (atTop ×ˢ 𝓝 x)
      (fun z : ℕ × L => fun ω => dy z.1 • u (Cocycle.atRay e z.1 z.2) ω) 0 := by
  refine MomentLimit.zero_iff.mpr ⟨Eventually.of_forall (fun z _ hp =>
    (hu (Cocycle.atRay e z.1 z.2) _ hp).const_smul (dy z.1)),fun p hp ht => ?_⟩
  let B := e.exp '' Metric.closedBall x 1
  have hb : IsCompact B := (isCompact_closedBall _ _).image e.exp.continuous
  have ht' : Tendsto (fun n : ℕ => 2^n : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le lpNorm_nonneg,?_⟩
  intro ε he
  have el := ht'.eventually (small B hb p hp ht _ (half_pos he))
  filter_upwards [el.prod_mk (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ) < 1))]
    with z hz
  have mem : Cocycle.atRay e z.1 z.2 ∈ B^(2^z.1) := by
    rw [Cocycle.atRay,radius,← e.nat_pow]
    exact Set.pow_mem_pow (mem_image_of_mem _ hz.2)
  have bd : lpNorm (u (Cocycle.atRay e z.1 z.2)) p μ ≤ ε / 2 * radius z.1 := hz.1 _ mem
  rw [lp_scalar,abs_of_pos (dy_pos _),dy,inv_mul_lt_iff₀ (radius_pos _)]
  exact bd.trans_lt (by nlinarith [radius_pos z.1])

end QINilpotent.PaperI.Scaling
