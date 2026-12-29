module

public import QINilpotent.PaperI.ScaleDyadic.Correction

/-! At weight at least two the two copies together contribute at most one half of the previous norm. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G]
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) (Q : Split D)
variable (e : ExpChart G L)

omit [IsProbabilityMeasure μ] in
theorem piece_step {i : ℕ} (hi : 0 < i) (n : ℕ) (x : L)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞) :
    lpNorm (F.piece Q e i (n+1) x) p μ ≤
      lpNorm (F.piece Q e i n x) p μ / 2 + lpNorm (F.error Q e i n x) p μ := by
  let u := F.piece Q e i n x
  let v (ω : Ω) := u (F.shift (atRay e n x) ω)
  let w := F.error Q e i n x
  have a : HasMoments μ u := F.piece_mem Q e i n x
  have b : HasMoments μ v := a.shift (F.mp _)
  have he : lpNorm v p μ = lpNorm u p μ := lp_shift p a (F.mp _)
  have h : lpNorm (u+v+w) p μ ≤ lpNorm u p μ + lpNorm u p μ + lpNorm w p μ := by
    refine (lpNorm_add_le ((a.add b) p ht) hp).trans ?_
    have t := lpNorm_add_le (g := v) (a p ht) hp
    rw [he] at t
    exact add_le_add_left t _
  rw [lp_ae _ (F.piece_double Q e i n x),lp_scalar,abs_of_nonneg (by positivity)]
  have hh := mul_le_mul (factor_small i hi) h lpNorm_nonneg (by norm_num)
  exact hh.trans (by change _ ≤ lpNorm u p μ / 2 + lpNorm w p μ
                     linarith [show 0 ≤ lpNorm w p μ from lpNorm_nonneg])

end Cocycle

end QINilpotent.PaperI.Scaling
