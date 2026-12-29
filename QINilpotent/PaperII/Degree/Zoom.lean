module

public import QINilpotent.PaperII.Degree.Linear

/-! Interpolate a change of origin and scale from the identity.
Both the affine chart and its inverse depend continuously on time.
We use this on the source and on the target independently. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {T G : Type*} [MetricSpace G]

theorem uniformlyProper.comp {P Q : T → G → G} (hp : uniformlyProper P)
    (hq : uniformlyProper Q) : uniformlyProper (fun t => P t ∘ Q t) := by
  intro s hs
  obtain ⟨K,hK,b⟩ := hp s hs
  obtain ⟨L,hL,d⟩ := hq K hK
  exact ⟨L,hL,fun t x hx => d t (b t hx)⟩

variable {L V : Type*} [Group G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)

noncomputable def slide (e : ExpChart G L) (x : G) (t : unitInterval) :=
  e.exp ((t : ℝ) • e.exp.symm x)

noncomputable def zoom (e : ExpChart G L) (D : Dilations G) (x : G) (r : ℝ)
    (t : unitInterval) (u : G) := slide e x t * D.δ (Real.exp (t * Real.log r)) u

noncomputable def unzoom (e : ExpChart G L) (D : Dilations G) (x : G) (r : ℝ)
    (t : unitInterval) (u : G) := (D.δ (Real.exp (t * Real.log r))).symm ((slide e x t)⁻¹ * u)

omit [IsTopologicalGroup G] in
theorem slide_continuous (e : ExpChart G L) (x : G) : Continuous (slide e x) :=
  e.exp.continuous.comp (continuous_subtypeVal.smul continuous_const)

omit [IsTopologicalGroup G] in
theorem slide_zero (e : ExpChart G L) (x : G) : slide e x 0 = 1 := by simp [slide,e.zero]

omit [IsTopologicalGroup G] in
theorem slide_one (e : ExpChart G L) (x : G) : slide e x 1 = x := by simp [slide]

variable [FiniteDimensional ℝ L]

include H in
theorem zoom_cont (x : G) (r : ℝ) : Continuous (Function.uncurry (zoom e D x r)) :=
  ((slide_continuous e x).comp continuous_fst).mul
    (H.cont_dilation.comp (((continuous_subtypeVal.comp continuous_fst).mul
      continuous_const).prodMk continuous_snd))

include H in
theorem unzoom_cont (x : G) (r : ℝ) : Continuous (Function.uncurry (unzoom e D x r)) := by
  have eq : Function.uncurry (unzoom e D x r) = fun p : unitInterval × G =>
      D.δ (Real.exp (-(p.1 * Real.log r))) ((slide e x p.1)⁻¹ * p.2) := by
    funext p
    simp only [Function.uncurry,unzoom,Real.exp_neg,H.generates.symm (Real.exp_pos _)]
  rw [eq]
  exact H.cont_dilation.comp (((continuous_subtypeVal.comp continuous_fst).mul
    continuous_const).neg.prodMk (((slide_continuous e x).comp continuous_fst).inv.mul continuous_snd))

include H in
theorem delta_one (x : G) : D.δ 1 x = x := by
  have he := H.generates.multiply zero_lt_one zero_lt_one x
  rw [one_mul] at he
  exact (D.δ 1).injective he

include H in
theorem zoom_proper (x : G) (r : ℝ) : uniformlyProper (zoom e D x r) :=
  uniformlyProper_of_inverse (Q := unzoom e D x r) (by intros; simp [zoom,unzoom]) (unzoom_cont H x r)

include H in
theorem unzoom_proper (x : G) (r : ℝ) : uniformlyProper (unzoom e D x r) :=
  uniformlyProper_of_inverse (Q := zoom e D x r) (by intros; simp [zoom,unzoom]) (zoom_cont H x r)

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem delta_lip (D : Dilations G) {r : ℝ} (hr : 0 < r) : LocallyLipschitz (D.δ r) := by
  have lip : LipschitzWith ⟨r, hr.le⟩ (D.δ r) :=
    LipschitzWith.of_dist_le_mul fun x y => (D.scale hr x y).le
  exact lip.locallyLipschitz

variable [IsIsometricSMul G G]

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem zoom_lip (e : ExpChart G L) (D : Dilations G) (x : G) (r : ℝ) (t : unitInterval) :
    LocallyLipschitz (zoom e D x r t) :=
  (isometry_mul_left (slide e x t)).lipschitzWith.locallyLipschitz.comp
    (delta_lip D (Real.exp_pos _))

include H in
theorem unzoom_lip (x : G) (r : ℝ) (t : unitInterval) :
    LocallyLipschitz (unzoom e D x r t) := by
  unfold unzoom
  simp only [H.generates.symm (Real.exp_pos _)]
  exact (delta_lip D (inv_pos.mpr (Real.exp_pos _))).comp
    (isometry_mul_left _).lipschitzWith.locallyLipschitz

end QINilpotent.PaperII.Degree
