module

public import QINilpotent.PaperI.WordScaling.Blow

/-! At ordinary scaling the two tests are precisely the rescaled second and third coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology
open scoped NNReal ContDiff Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {N M : Type*} [Group N] [MetricSpace N] [IsTopologicalGroup N]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart N M} {j : V →ₗ[ℝ] M} {D' : Dilations N} {m : ℕ}
    (T : Stratified d D' j m)
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace Extension
variable {H T} (Q : Extension H T Z)
variable [IsIsometricSMul G G]

attribute [local instance] Submodule.isClosed_of_finiteDimensional homogeneousQuotient isometric_quotient
variable {I : Type*} {l : Filter I} {g : I → G → V} {f : G → V}
variable (hf : LipschitzWith K f) {r : ℝ} (hr : 0 < r)
omit [FiniteDimensional ℝ M]
include hr hf

theorem normal_pair (w : List V) (v : V) :
    Q.pair (normalFirst D r f) w v =
      (r^2) • Q.pair f (w.map (fun v => r⁻¹ • v)) v := by
  rw [pair,pair,normal_travel H hf hr,H.truncation.scale₂ _ hr,smul_apply,map_smul]

theorem normal_top (w : List V) :
    Q.top (normalFirst D r f) w =
      (r^3) • Q.top f (w.map (fun v => r⁻¹ • v)) := by
  rw [top,top,normal_travel H hf hr,H.truncation.scale₃ _ hr,map_smul]

end Extension

end QINilpotent.PaperI.Geometry
