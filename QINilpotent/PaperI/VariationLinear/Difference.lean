module

public import QINilpotent.PaperI.VariationLinear.Pure

/-! Telescope the three arguments of a triple separately. Only pointwise convergence of the moving linear maps is used. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (R : Triple V Z)

theorem triple_limit {l : Ultrafilter ℕ} {a b d : ℕ → V} {x y z : V}
    (ha : Tendsto a (l : Filter ℕ) (𝓝 x)) (hb : Tendsto b (l : Filter ℕ) (𝓝 y))
    (hd : Tendsto d (l : Filter ℕ) (𝓝 z)) :
    Tendsto (fun n => R.T (a n) (b n) (d n)) (l : Filter ℕ) (𝓝 (R.T x y z)) := by
  have hc : Continuous (fun p : V × V × V => cross R p.2.1 p.2.2 p.1) := by fun_prop
  exact (hc.tendsto _).comp (ha.prodMk_nhds (hb.prodMk_nhds hd))

omit [FiniteDimensional ℝ V] in
theorem triple_diff (A B : V →ₗ[ℝ] V) (x y z : V) {ε : ℝ} (he : 0 < ε) :
    let P := B + ε • A
    ε⁻¹ • (R.T (P x) (P y) (P z) - R.T (B x) (B y) (B z)) =
      R.T (A x) (P y) (P z) + R.T (B x) (A y) (P z) + R.T (B x) (B y) (A z) := by
  dsimp only
  rw [← smul_right_inj he.ne',smul_inv_smul₀ he.ne']
  simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  module

end QINilpotent.PaperI.Geometry.Variation
