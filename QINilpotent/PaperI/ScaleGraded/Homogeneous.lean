module

public import QINilpotent.PaperI.ScaleGraded.Conjugation

/-! The bracket of symbols is the symbol of the bracket. The old filtration is central for the new product. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology PaperII
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]

theorem ad_symbol {x y : L} {i j : ℕ} (hx : x ∈ series C i) (hy : y ∈ series C j) :
    P.chart.ad (P.pr i x) (P.pr j y) = P.pr (i+j+1) (e.ad x y) := by
  have eq := fill (P.poly_br PolynomialMap.identity
    (P.poly_mono i PolynomialMap.identity (.const x))
    (P.poly_mono j PolynomialMap.identity (.const y))).continuous
    (P.poly_mono (i+j+1) PolynomialMap.identity (.const (e.ad x y))).continuous
    (fun t ht => by
      rw [← P.mono_inv ht hx,← P.mono_inv ht hy,← P.mono_inv ht (ad_series C hx hy),
        P.br_scale,map_smul e.ad,smul_apply,map_smul (e.ad _),smul_smul,← pow_add,
        show i+1+(j+1) = i+j+1+1 by omega]) 0
  rwa [P.mono_limit hx,P.mono_limit hy,P.mono_limit (ad_series C hx hy),← P.chart_ad] at eq

theorem ad_piece (x y : L) (i j : ℕ) :
    P.chart.ad (P.pr i x) (P.pr j y) = P.pr (i+j+1) (e.ad (P.pr i x) (P.pr j y)) := by
  simpa only [pr_pr] using P.ad_symbol (P.pr_mem i x) (P.pr_mem j y)

theorem ad_lower (x : L) {p : ℕ} {y : L} (hy : y ∈ series C p) :
    P.chart.ad x y ∈ series C (p+1) := by
  rw [P.chart_ad,P.br_zero]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  by_cases hj : j < p
  · rw [P.kill hj hy,map_zero,map_zero]
    exact Submodule.zero_mem _
  · exact (intrinsic C).nested (show p+1 ≤ i+j+1 by omega) (P.pr_mem _ _)

noncomputable def central : CentralFiltration P.chart c where
  smooth := P.smooth
  stage := series C
  start := (intrinsic C).start
  stop := (intrinsic C).stop
  nested := (intrinsic C).nested
  lower := fun x _ _ h => P.ad_lower x h

end Split

end QINilpotent.PaperI.Scaling
