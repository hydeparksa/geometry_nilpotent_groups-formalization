module

public import QINilpotent.PaperI.BoxReadings.Common

/-! Undo the box change after lifting. For the middle reading it is essential to stretch the test vector too. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise
open Variation

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) (U : Substitution H)
variable (Q : Set G) {κ σ d C K R : ℝ} {m n j : ℕ}
variable {f M U Q}
variable {ρ : ℝ}

variable [IsIsometricSMul G G]
namespace Record
variable (z : Record f M U Q κ σ C n)
variable {q : L →ₗ[ℝ] Z} (hq : Realises H τ q)

omit [IsIsometricSMul G G]

omit [FiniteDimensional ℝ V] in
theorem undo (x : G) : U.act (stretch f z.r z.t) (U.act z.back x) = U.act (clean f) x := by
  have he : (stretch f z.r z.t).comp z.back = clean f := by
    ext v
    exact stretch_cancel f z.range.rpos z.tpos _
  rw [← MonoidHom.comp_apply,← U.comp,he]

include hq

theorem undo_w (x : G) (v : V) :
    project U f q z.r z.t (H.truncation.w (U.act z.back x) v) =
      (Variation.factor z.r z.t)⁻¹ • q (H.truncation.w x (stretch f z.r z.t v)) := by
  rw [project,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    H.layer_eq (Substitution.w_mem H _ _)]
  change (Variation.factor z.r z.t)⁻¹ • q (U.logMap (stretch f z.r z.t) _) = _
  rw [← U.on_w,z.undo,clean_w U f hq]

theorem undo_z (x : G) :
    project U f q z.r z.t (H.truncation.z (U.act z.back x)) =
      (Variation.factor z.r z.t)⁻¹ • q (H.truncation.z x) := by
  rw [project,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    H.layer_eq (Substitution.z_mem H _)]
  change (Variation.factor z.r z.t)⁻¹ • q (U.logMap (stretch f z.r z.t) _) = _
  rw [← U.on_z,z.undo,clean_z U f hq]

end Record

end QINilpotent.PaperI.Geometry
