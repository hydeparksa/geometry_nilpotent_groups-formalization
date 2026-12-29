module

public import QINilpotent.PaperI.VariationLaw.Defects

/-! The divided second reading changes by the sum of the two readings and the quadratic defect. -/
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

noncomputable def second (ε : ℝ) (x : G) := ε⁻¹ • T.w x

noncomputable def third (ε : ℝ) (x : G) := ε⁻¹ • T.z x

theorem recover₂ (he : 0 < ε) (x : G) : ε • second T ε x = T.w x :=
  smul_inv_smul₀ he.ne' _

theorem recover₃ (he : 0 < ε) (x : G) : ε • third T ε x = T.z x :=
  smul_inv_smul₀ he.ne' _

theorem update₂ (he : 0 < ε) (hx : P.p x = ε • p) (hy : P.p y = ε • q) (v : V) :
    second T ε (transport P v x * y) =
      second T ε x + second T ε y + defect₂ R ε v p q := by
  rw [← smul_right_inj he.ne']
  rw [recover₂ T he,mul_w,transport_p,transport_w,hx,hy,
    map_smul,map_smul,map_smul,smul_apply,← recover₂ T he x,← recover₂ T he y,defect₂]
  module

end QINilpotent.PaperI.Geometry.Variation
