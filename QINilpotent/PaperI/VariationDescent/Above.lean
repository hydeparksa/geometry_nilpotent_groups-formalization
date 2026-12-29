module

public import QINilpotent.PaperI.VariationDescent.Equal

/-! The model contributes exactly zero on the heavy triples at each scale. Passing to the limit tests the infinitesimal motion. -/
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
variable (hq : Realises H τ q) (hb : ∀ n, IsBlock f (m.A n))
    {a b d : ℚ} {x y z : V}
include hq hb

omit h hl hp test [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem upper_model {r t : ℝ} (n : ℕ) (hx : x ∈ f.layer a) (hy : y ∈ f.layer b)
    (hz : z ∈ f.layer d) (gt : 2 < a+b+d) :
    project U f q r t (H.tensor.T (m.A n x) (m.A n y) (m.A n z)) = 0 := by
  have ha := hb n _ _ hx
  have hc := hb n _ _ hy
  have he := hb n _ _ hz
  rw [project_triple,hq,stretch_layer f ha,stretch_layer f hc,stretch_layer f he]
  simp only [map_smul,LinearMap.smul_apply,f.above_two ha hc he gt,smul_zero]

omit [IsIsometricSMul G G] in
theorem Reads.above (hx : x ∈ f.layer a) (hy : y ∈ f.layer b) (hz : z ∈ f.layer d)
    (gt : 2 < a+b+d) (hw : wordPoint H w = e.exp (H.tensor.T x y z)) : p (W w) = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (hp.moving hl (h w).2)
    (test.above hx hy hz gt hw) (Eventually.of_forall fun n => ?_)
  change project U f q (r n) (t n) (m.top n w) = _
  rw [top,relative,model,hw,map_pure,third,pure_sub,smul_sub,map_sub,map_smul _ _ (H.tensor.T _ _ _),
    upper_model hq hb n hx hy hz gt,smul_zero,sub_zero]
  rfl

end Motion

end QINilpotent.PaperI.Geometry.Variation
