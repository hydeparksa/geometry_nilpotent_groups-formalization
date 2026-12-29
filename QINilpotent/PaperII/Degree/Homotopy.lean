module

public import QINilpotent.PaperII.Degree.ClosedFamily

/-! The smooth degree integral in logarithmic coordinates. The test
form is closed by dimension. Its pullback along a homotopy is closed
on the cylinder, so the two end integrals agree when the homotopy
misses the target test wherever the source cut-off varies. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {n : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {χ : L → ℝ}
    {η : L → ℝ} {F : ℝ × L → L}

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
theorem above_top (u : Basis (Fin n) ℝ L) (α : Form L (n+1)) : α = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply u.ext_alternating
  intro v hv
  have h := Fintype.card_le_of_injective v hv
  simp at h

noncomputable def chartIntegral (χ η : L → ℝ) (f : L → L) :=
  ∫ x, χ x * (η (f x) * (fderiv ℝ f x).det) ∂ν

noncomputable def cylinder (u : Basis (Fin n) ℝ L) (η : L → ℝ) (F : ℝ × L → L)
    (p : ℝ × L) := (η (F p) • volumeForm u).compContinuousLinearMap (fderiv ℝ F p)

omit [MeasurableSpace L] [BorelSpace L] in
theorem cylinder_smooth (u : Basis (Fin n) ℝ L) (hη : ContDiff ℝ ∞ η)
    (hf : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (cylinder u η F) := by
  apply smooth_of_eval
  intro v
  exact smooth_eval ((hη.comp hf).smul (contDiff_const (c := volumeForm u)))
    (v := fun p j => fderiv ℝ F p (v j))
    (contDiff_pi.mpr fun _ => (hf.fderiv_right (by simp)).clm_apply contDiff_const)

omit [MeasurableSpace L] [BorelSpace L] in
theorem cylinder_closed (u : Basis (Fin n) ℝ L) (hη : ContDiff ℝ ∞ η)
    (hf : ContDiff ℝ ∞ F) (p : ℝ × L) : extDeriv (cylinder u η F) p = 0 := by
  have h := (hη.smul (contDiff_const (c := volumeForm u))).differentiable (by simp)
  have he := extDeriv_pullback (h (F p)) (hf.contDiffAt (x := p)) (by simp)
  have z := above_top u (extDeriv (η • fun _ => volumeForm u) (F p))
  rw [z] at he
  exact he

omit [MeasurableSpace L] [BorelSpace L] in
theorem cylinder_slice (u : Basis (Fin n) ℝ L) (hf : ContDiff ℝ ∞ F) (t : ℝ) (x : L) :
    cylinder u η F (t,x) (fun j => (0,u j)) =
      η (F (t,x)) * (fderiv ℝ (fun y => F (t,y)) x).det := by
  have hd := (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  let T := fderiv ℝ (fun y => F (t,y)) x
  have he : fderiv ℝ F (t,x) ∘ (fun j => (0,u j)) = T ∘ u :=
    funext fun j => (DFunLike.congr_fun hd.fderiv (u j)).symm
  rw [cylinder,ContinuousAlternatingMap.compContinuousLinearMap_apply,he,
    smul_apply,volume_apply]
  change η (F (t,x)) * u.det (T.toLinearMap ∘ u) = _
  rw [u.det_comp,u.det_self,mul_one]

theorem smooth_homotopy (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hη : ContDiff ℝ ∞ η) (hf : ContDiff ℝ ∞ F)
    (kill : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, fderiv ℝ χ x ≠ 0 → η (F (t,x)) = 0) :
    chartIntegral ν χ η (fun x => F (0,x)) = chartIntegral ν χ η (fun x => F (1,x)) := by
  let u := finBasis ℝ L
  have h := closed_const ν hχ hc (cylinder_smooth u hη hf) (cylinder_closed u hη hf) u
    (fun t ht x hx => by rw [cylinder,kill t ht x hx,zero_smul]; rfl)
  simpa only [cylinder_slice u hf] using! h

end QINilpotent.PaperII.Degree
