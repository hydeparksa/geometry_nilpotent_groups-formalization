module

public import QINilpotent.PaperI.ExampleWaves.Hessian

/-! In mixed coordinates the Jacobian identity follows from equality of the two mixed derivatives. No division by a Jacobian is required. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal

variable {t : ℝ} (ht : |t| < strip.δ)

theorem mixed (t : ℝ) (p : Plane) :
    strip.move t p = (t * W (strip.location t p),-t * U (strip.location t p)) := by
  simp [Recipe.move,Recipe.field,Recipe.b,strip]

include ht in
theorem d_mixed (p v : Plane) :
    let a := fderiv ℝ (strip.move t) p v
    let l := strip.location t p
    a.1 = t * (xy l * v.1 + yy l * (v.2+a.2)) ∧
    a.2 = -t * (xx l * v.1 + xy l * (v.2+a.2)) := by
  let a := fderiv ℝ (strip.move t) p v
  let r (s : ℝ) := p+s • v
  have hd := line_derivative (strip.moved ht).smooth p v
  have hq : HasDerivAt (fun s => strip.location t (r s)) (v.1,v.2+a.2) 0 := by
    simp only [Recipe.location,← strip.y ht]
    exact (x_derivative p v).prodMk ((y_derivative p v).add hd.snd)
  have hu := ((first.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hq).const_mul (-t)
  have hw := ((second.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hq).const_mul t
  simp only [r,zero_smul,add_zero,dW,dU] at hu hw
  simp only [mixed] at hd
  have he := hd.unique (hw.prodMk hu)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem det_smul (t : ℝ) (L : Plane →L[ℝ] Plane) : det (t • L) = t^2 * det L := by
  simp [det,area]
  ring

include ht in
theorem dmove (p : Plane) :
    fderiv ℝ (strip.move t) p = t • fderiv ℝ (strip.field t) p :=
  (((strip.packet.slice ht).smooth.differentiable (by simp) p).hasFDerivAt.const_smul t).fderiv

include ht in
theorem trace (p : Plane) :
    (fderiv ℝ (strip.move t) p i).1 + (fderiv ℝ (strip.move t) p j).2 + t^2 * jac t p = 0 := by
  have a := (d_mixed ht p i).1
  obtain ⟨b,d⟩ := d_mixed ht p j
  simp only [i,j,mul_one,mul_zero,zero_add] at a b d
  rw [jac,← det_smul,← dmove ht,det,area]
  unfold i j
  rw [a,b]
  linear_combination d

end QINilpotent.PaperI.Examples.Contact.Waves
