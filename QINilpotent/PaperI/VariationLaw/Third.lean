module

public import QINilpotent.PaperI.VariationLaw.Second

/-! The cubic defect includes the change of the second reading during conjugation. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {G L V Z : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {e : ExpChart G L} {D : Dilations G} {P : Horizontal e D V}
    {R : Triple V Z} (T : Truncation P R)
variable {x y : G} {p q : V} {ε : ℝ}

theorem update₃ (he : 0 < ε) (hx : P.p x = ε • p) (hy : P.p y = ε • q) (v : V) :
    third T ε (transport P v x * y) =
      third T ε x + third T ε y + defect₃ R ε v p q (second T ε x) (second T ε y) := by
  rw [← smul_right_inj he.ne',recover₃ T he,mul_z,transport_p,transport_z,transport_w,hx,hy,
    ← recover₂ T he x,← recover₂ T he y,← recover₃ T he x,← recover₃ T he y,defect₃]
  simp only [map_sub,map_smul,sub_apply,smul_apply]
  module

end QINilpotent.PaperI.Geometry.Variation
