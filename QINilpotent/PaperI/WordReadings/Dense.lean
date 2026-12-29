module

public import QINilpotent.PaperI.WordBisection.Bound

/-! Convergence on countably many test points for uniformly Lipschitz maps. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G V : Type*} [MetricSpace G] [NormedAddCommGroup V] {K : ℝ≥0}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem dense_limit {I : Type*} {l : Filter I} {d : ℕ → G} (hd : DenseRange d)
    {g : I → G → V} {f : G → V} (hf : LipschitzWith K f) (hg : ∀ i, LipschitzWith K (g i))
    (h : ∀ n, Tendsto (fun i => g i (d n)) l (𝓝 (f (d n)))) (x : G) :
    Tendsto (fun i => g i x) l (𝓝 (f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := hd.exists_dist_lt x (by positivity : 0 < ε / (3*(K+1 : ℝ)))
  have hb : (K:ℝ) * dist x (d n) < ε/3 := by
    have hu := (lt_div_iff₀ (by positivity : 0 < 3*(K+1:ℝ))).mp hn
    linarith [dist_nonneg (x := x) (y := d n)]
  filter_upwards [Metric.tendsto_nhds.mp (h n) (ε/3) (by positivity)] with i hi
  have b := hf.dist_le_mul x (d n)
  rw [dist_comm (f x)] at b
  linarith only [hb,b,hi,(hg i).dist_le_mul x (d n),
    dist_triangle (g i x) (g i (d n)) (f x),dist_triangle (g i (d n)) (f (d n)) (f x)]

end QINilpotent.PaperI.Geometry
