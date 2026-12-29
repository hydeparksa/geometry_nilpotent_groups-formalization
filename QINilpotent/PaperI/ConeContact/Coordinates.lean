module

public import QINilpotent.PaperI.ConeIncrements.Propagate

/-! The three displacement coordinates in the cone, reading the second one by bracketing with the first stratum. -/
@[expose] public section
namespace QINilpotent.PaperI.Cones
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology NNReal MeasureTheory Measure

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) {B : G → G}

noncomputable def middle (B : G → G) (x : G) : V →ₗ[ℝ] L :=
  (H.truncation.w (x⁻¹ * B x)).toLinearMap

noncomputable def third (B : G → G) := relativeCoord B H.truncation.z

def System (B : G → G) :=
  HorizontalSystem H.horizontal H.tensor (offset H.horizontal B) (middle H B) (third H B)

theorem read_cont (v : V) : Continuous (fun x => H.truncation.w x v) :=
  H.truncation.cw.clm_apply continuous_const

theorem read_scale (v : V) (r : ℝ) (h : 0 < r) (y : G) :
    H.truncation.w (D.δ r y) v = (r^2) • H.truncation.w y v := by
  rw [H.truncation.scale₂ r h,smul_apply]

theorem read_one (v : V) : H.truncation.w 1 v = 0 := by
  have a : H.truncation.w 1 = 0 :=
    congrArg (fun q : Coords V L => q.2.1) H.truncation.law.unit
  rw [a,zero_apply]

theorem third_one : H.truncation.z 1 = 0 :=
  congrArg (fun q : Coords V L => q.2.2) H.truncation.law.unit

omit [FiniteDimensional ℝ V] in
theorem offset_cont (b : Centred D B) : Continuous (offset H.horizontal B) :=
  (H.horizontal.cont.comp b.lip.choose_spec.continuous).sub H.horizontal.cont

theorem middle_cont (b : Centred D B) (v : V) : Continuous (fun x => middle H B x v) :=
  (read_cont H v).comp (continuous_id.inv.mul b.lip.choose_spec.continuous)

theorem third_cont (b : Centred D B) : Continuous (third H B) :=
  H.truncation.cz.comp (continuous_id.inv.mul b.lip.choose_spec.continuous)

end QINilpotent.PaperI.Cones
