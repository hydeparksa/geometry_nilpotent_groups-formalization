module

public import QINilpotent.PaperI.VariationWords.Data

/-! The lifted path along an appended letter and its displacement from the linear model. -/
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

theorem first_relative (n : ℕ) (w : List V) :
    H.horizontal.p (m.relative n w) = m.ε n • m.g n (wordPoint H w) := by
  obtain ⟨_,hf⟩ := m.lip n
  rw [relative,H.horizontal.add,H.horizontal.inv,model,U.proj,travel_first H hf,m.base,
    sub_zero,m.expansion,neg_add_cancel_left]

theorem trace (n : ℕ) (w : List V) (v : V) :
    Trace H.horizontal (m.A n v) (m.curve n w v) (m.first n w v) (m.ε n) := by
  obtain ⟨_,hf⟩ := m.lip n
  constructor
  · obtain ⟨_,hp⟩ := path_lip H.horizontal (wordPoint H w) v
    obtain ⟨_,hl⟩ := (arc_spec H (hf.comp hp)).2.1
    unfold curve
    simp only [travel_line H hf]
    exact ⟨_,(isometry_mul_left _).lipschitzWith.comp hl⟩
  intro s t
  simp only [curve,travel_first H hf,m.expansion,first,wordPoint,H.horizontal.add,
    Horizontal.lift,H.horizontal.proj,map_add]
  simp only [map_smul,sub_smul,smul_sub]
  abel

theorem relative_zero (n : ℕ) (w : List V) (v : V) :
    m.relative n ((0:ℝ) • v :: w) = m.relative n w := by
  obtain ⟨_,hf⟩ := m.lip n
  obtain ⟨_,hp⟩ := path_lip H.horizontal (wordPoint H w) v
  rw [relative,travel_line H hf,(arc_spec H (hf.comp hp)).1,mul_one,wordPoint,zero_smul,
    Horizontal.lift,map_zero,e.zero,mul_one]
  rfl

end Motion

end QINilpotent.PaperI.Geometry.Variation
