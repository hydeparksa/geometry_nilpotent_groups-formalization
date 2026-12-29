module

public import QINilpotent.PaperI.VariationDescent.Translation

/-! First descend the second variation, then use its independence of the word to cancel the remaining correction in the third. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]

variable {U : Substitution H}
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι) (q : L →ₗ[ℝ] Z)
    {r t : ℕ → ℝ} {l : Ultrafilter ℕ}
variable {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable [IsIsometricSMul G G] {m : Motion U l B u} {w w' : List V}
variable {f q} {p : L →ₗ[ℝ] Z}
    {Y : List V → V →L[ℝ] L} {W : List V → L} (h : m.Reads Y W)
    (hl : (l : Filter ℕ) ≤ atTop) (hp : Limit U f q r t p) (test : Tests U f q l r t m.ε m.F)
include h hl hp test

theorem Reads.equal_second (hw : wordPoint H w = wordPoint H w') (v : V) :
    p (Y w v) = p (Y w' v) := by
  have g := hp.moving hl ((eval_limit (h w).1 (tendsto_const_nhds (x := v))).sub
    (eval_limit (h w').1 (tendsto_const_nhds (x := v))))
  have eq := tendsto_nhds_unique_of_eventuallyEq g (test.middle hw v)
    (Eventually.of_forall fun n => (m.same_second f q hw n (r n) (t n) v).symm)
  rwa [map_sub,sub_eq_zero] at eq

theorem Reads.equal_third (hw : wordPoint H w = wordPoint H w') :
    p (W w) = p (W w') := by
  have a := m.columns (H.horizontal.p (wordPoint H w'))
  have g := hp.moving hl (((h w).2.sub (h w').2).add
    (((eval_limit (h w).1 a).sub (eval_limit (h w').1 a)).const_smul (1/2:ℝ)))
  have eq := tendsto_nhds_unique_of_eventuallyEq g (test.top hw)
    (Eventually.of_forall fun n => (m.same_third f q hw n (r n) (t n)).symm)
  rwa [map_add,map_smul,map_sub,map_sub,h.equal_second hl hp test hw,sub_self,smul_zero,
    add_zero,sub_eq_zero] at eq

end Motion

end QINilpotent.PaperI.Geometry.Variation
