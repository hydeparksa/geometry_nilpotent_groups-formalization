module

public import QINilpotent.PaperI.ExampleWaves.Boundary
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The full area vanishes. We integrate the exterior derivative of the one-form with coefficient equal to the product of the two displacement components. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

variable {f : Plane → Plane}

noncomputable def flux (f : Plane → Plane) (v p : Plane) :=
  (f p).1 * (f p).2 * (fderiv ℝ f p v).2

theorem strip_flux (h : Strip f) (v : Plane) : Strip (flux f v) := by
  refine ⟨(h.smooth.fst.mul h.smooth.snd).mul (h.diff.smooth.clm_apply contDiff_const).snd,
    fun x y => ?_,fun p hp => ?_⟩
  · simp only [flux,h.period x y,h.diff.period x y]
  simp [flux,h.flat p hp]

theorem dflux (h : Strip f) (p v w : Plane) :
    let a := f p
    let b := fderiv ℝ f p w
    let c := fderiv ℝ f p v
    direction (flux f v) w p =
      (b.1 * a.2 + a.1 * b.2) * c.2 + a.1 * a.2 * (fderiv ℝ (fderiv ℝ f) p w v).2 := by
  have hd := line_derivative h.smooth p w
  have hh := (line_derivative h.diff.smooth p w).clm_apply (hasDerivAt_const _ v)
  have he := (line_derivative (strip_flux h v).smooth p w).unique
    ((HasDerivAt.mul hd.fst hd.snd).mul hh.snd)
  simpa only [direction,Pi.mul_apply,zero_smul,add_zero,map_zero] using he

theorem divergence (h : Strip f) (p : Plane) :
    (f p).2 * det (fderiv ℝ f p) = direction (flux f j) i p - direction (flux f i) j p := by
  have he := (h.smooth.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  simp only [dflux h,he.eq i j,det,area]
  ring

theorem full (h : Strip f) :
    avg (fun p => (f p).2 * det (fderiv ℝ f p)) = 0 := by
  simp only [divergence h]
  rw [avg_sub (direction_cont (strip_flux h _) _) (direction_cont (strip_flux h _) _),
    no_horizontal (strip_flux h _),no_vertical (strip_flux h _),sub_zero]

end QINilpotent.PaperI.Examples.Contact.Waves
