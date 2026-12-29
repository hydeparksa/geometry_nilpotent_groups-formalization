module

public import QINilpotent.PaperI.ExampleWaves.Bumps

/-! The strip Hamiltonian with one first harmonic and one second harmonic. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal


theorem line_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (h : ContDiff ℝ ∞ f) (p v : Plane) :
    HasDerivAt (fun s : ℝ => f (p+s • v)) (fderiv ℝ f p v) 0 := by
  have hd := (hasDerivAt_id' (0:ℝ)).smul_const v |>.const_add p
  simpa only [zero_smul,add_zero,one_smul,Function.comp_def] using
    ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd)

theorem x_derivative (p v : Plane) :
    HasDerivAt (fun s : ℝ => (p+s • v).1) v.1 0 :=
  (show HasDerivAt (fun s : ℝ => p+s • v) v 0 by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p).fst

theorem y_derivative (p v : Plane) :
    HasDerivAt (fun s : ℝ => (p+s • v).2) v.2 0 :=
  (show HasDerivAt (fun s : ℝ => p+s • v) v 0 by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p).snd

noncomputable def H (p : Plane) := A p.2 * cos p.1 + B p.2 * sin (2*p.1)
noncomputable def U (p : Plane) := -A p.2 * sin p.1 + 2 * B p.2 * cos (2*p.1)
noncomputable def W (p : Plane) := deriv A p.2 * cos p.1 + deriv B p.2 * sin (2*p.1)

theorem periodic₂ (x : ℝ) :
    cos (2*(x+2*π)) = cos (2*x) ∧ sin (2*(x+2*π)) = sin (2*x) := by
  rw [show 2*(x+2*π) = 2*x+2*π+2*π by ring]
  simp

theorem energy : Strip H := by
  refine ⟨by unfold H; fun_prop,fun x y => ?_,fun p hp => ?_⟩
  · simp [H,(periodic₂ x).2]
  obtain ⟨h,_,k,_⟩ := flat hp
  simp [H,h,k]

theorem first : Strip U := by
  refine ⟨by unfold U; fun_prop,fun x y => ?_,fun p hp => ?_⟩
  · simp [U,(periodic₂ x).1]
  obtain ⟨h,_,k,_⟩ := flat hp
  simp [U,h,k]

theorem second : Strip W := by
  refine ⟨by unfold W; fun_prop,fun x y => ?_,fun p hp => ?_⟩
  · simp [W,(periodic₂ x).2]
  obtain ⟨_,h,_,k⟩ := flat hp
  simp [W,h,k]

theorem derivative (p v : Plane) : fderiv ℝ H p v = U p * v.1 + W p * v.2 := by
  have h := x_derivative p v
  have k := y_derivative p v
  have a := (smoothA.differentiable (by simp) _).hasDerivAt.comp 0 k
  have b := (smoothB.differentiable (by simp) _).hasDerivAt.comp 0 k
  have d := (line_derivative energy.smooth p v).unique
    ((a.mul h.cos).add (b.mul (h.const_mul 2).sin))
  simp only [Function.comp_apply,zero_smul,add_zero] at d
  rw [d]
  unfold U W
  ring

noncomputable def strip : Recipe := ⟨1,0,H,U,W,energy,first,second,derivative⟩

end QINilpotent.PaperI.Examples.Contact.Waves
