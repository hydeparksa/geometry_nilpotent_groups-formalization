module

public import QINilpotent.PaperII.Paths.Contact

/-! Relative coordinates based at a varying source point. The
centres are held fixed when differentiating along each segment. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    {B : G ≃ G} {K J : ℝ≥0} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]

open Stratified

def relativeLog (e : ExpChart G L) (D : Dilations G) (F : G → G) (r : ℝ) (g : G) :=
  Stratified.displacement e (rescale D F g r)

noncomputable def higherLog (F : G → G) (g y : G) :=
  relativeLog e D F 1 g y - i (H.offset (rescale D F g 1) y)

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]
  [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem relative_start (e : ExpChart G L) (D : Dilations G) (F : G → G) (r : ℝ) (g : G) :
    relativeLog e D F r g 1 = 0 := by
  rw [relativeLog,Stratified.displacement,rescale_one,inv_one,one_mul,← e.zero,e.exp.symm_apply_apply]

omit [FiniteDimensional ℝ L] [FiniteDimensional ℝ V] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem relative_cont (e : ExpChart G L) (D : Dilations G) (hf : Continuous F)
    (hr : 0 < r) : Continuous (Function.uncurry (relativeLog e D F r)) := by
  unfold Function.uncurry relativeLog Stratified.displacement rescale
  exact e.exp.symm.continuous.comp (continuous_snd.inv.mul
    ((D.symm_continuous hr).comp ((hf.comp continuous_fst).inv.mul
      (hf.comp (continuous_fst.mul ((D.continuous hr).comp continuous_snd))))))

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem relative_offset (F : G → G) (g y : G) :
    H.offset (rescale D F g 1) y = H.offset F (g*y) - H.offset F g := by
  rw [Stratified.offset,projected_rescale H.horizontal F g zero_lt_one,delta_one H,
    inv_one,one_smul,Stratified.offset,Stratified.offset,H.horizontal.add]
  abel

omit [FiniteDimensional ℝ V] [IsIsometricSMul G G] [LocallyCompactSpace G] in
include H in
theorem relative_pansu (hr : 0 < r) {g y : G} (h : pansuAt D B (g * D.δ r y)) :
    pansuAt D (rescale D B g r) y := by
  obtain ⟨A,h,c⟩ := h
  exact ⟨A,zoom_limit H hr ((moved_limit (B g)⁻¹ g).mpr h),c⟩

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem relative_gradient (hr : 0 < r) (B : G ≃ G) (g y : G) :
    Energy.gradient H (rescale D B g r) y = Energy.gradient H B (g * D.δ r y) := by
  change Energy.gradient H (zoom D (moved B (B g)⁻¹ g) r) y = _
  rw [gradient_zoom H _ hr,moved_gradient]

omit [IsIsometricSMul G G] [LocallyCompactSpace G] in
theorem relative_deriv (hr : 0 < r) {g z : G} {v : V} {t : ℝ}
    (h : pansuAt D B (g * D.δ r (z * e.exp (t • i v)))) :
    HasDerivAt (Stratified.along e (i v) (H.offset (rescale D B g r)) z)
      (Energy.gradient H B (g * D.δ r (z * e.exp (t • i v))) v) t := by
  rw [← relative_gradient H hr]
  exact offset_deriv H v (relative_pansu H hr h)

theorem relative_contact (hf : LipschitzWith K B) (hr : 0 < r) {g z : G} {v : V} {t : ℝ}
    (h : pansuAt D B (g * D.δ r (z * e.exp (t • i v)))) :
    let y := z * e.exp (t • i v)
    HasDerivAt (Stratified.along e (i v) (relativeLog e D B r g) z)
      (contactValue e (i v) (relativeLog e D B r g y)
        (i (Energy.gradient H B (g * D.δ r y) v))) t :=
  H.contact_at (rescale_lip D hf g hr).locallyLipschitz (relative_deriv H hr h)

end QINilpotent.PaperII.Energy
