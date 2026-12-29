module

public import QINilpotent.PaperI.BoxDomain.Product

/-! The two-parameter substitutions on the free group and the corresponding expression for the rescaled map. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {Ω : Type*}
variable (M : Family G V Ω) {H} (U : Substitution H)
variable {r t a h : ℝ}

noncomputable def boxAction (r t : ℝ) : G →* G :=
  U.act (stretch f r t)

omit [FiniteDimensional ℝ V]

theorem boxAction_mul (r a : ℝ) (ht : 0 < t) (hh : 0 < h) (w : G) :
    boxAction f U r t (boxAction f U a h w) = boxAction f U (r*a) (t*h) w := by
  rw [boxAction,boxAction,← MonoidHom.comp_apply,← U.comp,stretch_mul f _ _ ht hh]
  rfl

theorem boxAction_proj (r t : ℝ) (w : G) :
    H.horizontal.p (boxAction f U r t w) = stretch f r t (H.horizontal.p w) := U.proj _ _

theorem boxAction_eq (hr : 0 < r) (t : ℝ) (w : G) :
    boxAction f U r t w = D.δ r (aspect f U t w) := by
  have he : stretch f r t = (r • (LinearMap.id : V →ₗ[ℝ] V)).comp (stretch f 1 t) := by
    rw [stretch_scalar f r t]
    rfl
  rw [boxAction,he,U.comp,U.scale hr]
  rfl

theorem Family.box_eq (ω : Ω) (b : G) (hr : 0 < r) (t : ℝ) (w : G) :
    M.box f U ω b r t w =
      stretch f r⁻¹ t⁻¹ (clean f (M.move ω b (boxAction f U r t w))) := by
  rw [Family.box,normalBox,Family.ordinary,normalFirst,inv_inv,boxAction_eq f U hr,
    (clean_block f).stretch_apply,stretch_scalar f r⁻¹ t⁻¹,LinearMap.smul_apply,map_smul]

end QINilpotent.PaperI.Geometry
