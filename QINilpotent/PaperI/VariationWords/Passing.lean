module

public import QINilpotent.PaperI.VariationWords.Pieces

/-! Both polynomial defects specialise at zero. This also supplies an induction step for existence of the two limits. -/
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
variable {U : Substitution H} {l : Ultrafilter ℕ} {B : V →ₗ[ℝ] V} {u : G → V}
namespace Motion
variable (m : Motion U l B u) [IsIsometricSMul G G]
    {w : List V} {v : V} {s t : ℝ} {Y b : V →L[ℝ] L} {Z c' : L}

noncomputable def val (H : Stratified e D i c) (u : G → V) (w : List V) (v : V) (s : ℝ) :=
  u (wordPoint H ((s • v) :: w))

theorem passing
    (hy : Tendsto (fun n => m.middle n ((s • v) :: w)) (l : Filter ℕ) (𝓝 Y))
    (hz : Tendsto (fun n => m.top n ((s • v) :: w)) (l : Filter ℕ) (𝓝 Z))
    (hb : Tendsto (fun n => m.piece₂ n w v s t) (l : Filter ℕ) (𝓝 b))
    (hc : Tendsto (fun n => m.piece₃ n w v s t) (l : Filter ℕ) (𝓝 c')) :
    Tendsto (fun n => m.middle n ((t • v) :: w)) (l : Filter ℕ)
      (𝓝 (Y + b + -cross H.tensor ((t-s) • B v) (val H u w v s))) ∧
    Tendsto (fun n => m.top n ((t • v) :: w)) (l : Filter ℕ)
      (𝓝 (Z + c' + (-Y ((t-s) • B v) +
        (1/2:ℝ) • cross H.tensor ((t-s) • B v) (val H u w v s) ((t-s) • B v)))) := by
  have hp (r : ℝ) : Tendsto (fun n => m.first n w v r) (l : Filter ℕ)
      (𝓝 (val H u w v r)) := m.point _
  have h := m.small.prodMk_nhds (((m.columns v).const_smul (t-s)).prodMk_nhds
    ((hp s).prodMk_nhds ((hp t).sub (hp s))))
  have h₂ : Continuous (fun x : ℝ × V × V × V => defect₂ H.tensor x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    continuous₂ H.tensor (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h₃ : Continuous (fun x : (ℝ × V × V × V) × (V →L[ℝ] L) × (V →L[ℝ] L) =>
      defect₃ H.tensor x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2) :=
    continuous₃ H.tensor (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop)
  constructor
  · have g := (hy.add hb).add ((h₂.tendsto _).comp h)
    simp only [Function.comp_def,zero₂] at g
    exact g.congr' (Eventually.of_forall fun n => (m.middle_step n w v s t).symm)
  · have g := (hz.add hc).add ((h₃.tendsto _).comp (h.prodMk_nhds (hy.prodMk_nhds hb)))
    simp only [Function.comp_def,zero₃] at g
    exact g.congr' (Eventually.of_forall fun n => (m.top_step n w v s t).symm)

end Motion

end QINilpotent.PaperI.Geometry.Variation
