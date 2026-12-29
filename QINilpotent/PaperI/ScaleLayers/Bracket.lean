module

public import QINilpotent.PaperI.ScaleLayers.Monomial

/-! The rescaled bracket extends polynomially to the bracket of the associated graded algebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable {U : Type*} [AddCommGroup U] [Module ℝ U] {x y : U → L} {t : U → ℝ}

noncomputable def br (t : ℝ) (x y : L) :=
  ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
    P.mono (i+j+1) t (e.ad (P.pr i x) (P.pr j y))

theorem poly_br (ht : PolynomialMap t) (hx : PolynomialMap x) (hy : PolynomialMap y) :
    PolynomialMap (fun u => P.br (t u) (x u) (y u)) := by
  let a := (ContinuousLinearMap.coeLM ℝ).comp e.ad.toLinearMap
  exact PolynomialMap.sum _ fun i _ => PolynomialMap.sum _ fun j _ =>
    P.poly_mono _ ht ((hx.map (P.pr i)).bilinear (hy.map (P.pr j)) a)

theorem br_zero (x y : L) :
    P.br 0 x y = ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range c,
      P.pr (i+j+1) (e.ad (P.pr i x) (P.pr j y)) := by
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    P.mono_limit (ad_series C (P.pr_mem _ _) (P.pr_mem _ _))

theorem br_piece (t : ℝ) (x y : L) (i j : ℕ) :
    P.mono (i+j+1) t (e.ad (P.pr i (P.dil t x)) (P.pr j (P.dil t y))) =
      P.dil t (e.ad (P.pr i x) (P.pr j y)) := by
  rw [pr_dil,pr_dil,map_smul e.ad,smul_apply,map_smul (e.ad _),smul_smul,
    ← pow_add,show i+1+(j+1) = i+j+1+1 by omega,map_smul]
  exact P.mono_scale _ (ad_series C (P.pr_mem _ _) (P.pr_mem _ _))

theorem br_scale (t : ℝ) (x y : L) :
    P.br t (P.dil t x) (P.dil t y) = P.dil t (e.ad x y) := by
  unfold br
  simp_rw [br_piece,← map_sum,P.sum]
  exact congrArg (P.dil t) (by
    have hh := map_sum (ContinuousLinearMap.apply ℝ L y) (fun i => e.ad (P.pr i x))
      (Finset.range c)
    rw [← map_sum,P.sum] at hh
    exact hh.symm)

end Split

end QINilpotent.PaperI.Scaling
