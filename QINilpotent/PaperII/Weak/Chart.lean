module

public import QINilpotent.PaperII.Shared.Grading
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Paper II §2, red:module. Smooth functions in exponential coordinates
and their left invariant derivatives. Smoothness of the product is the
geometric input for this part. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Filter Topology
open scoped ContDiff

variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : ExpChart G L}

/-- The product in the exponential chart is smooth. -/
def smoothLaw (e : ExpChart G L) : Prop := ContDiff ℝ ∞ e.product

def smooth (e : ExpChart G L) (f : G → E) : Prop := ContDiff ℝ ∞ (f ∘ e.exp)

variable {f : G → E}

theorem smooth.continuous (hf : smooth e f) : Continuous f := by
  have h : Continuous (f ∘ e.exp) := ContDiff.continuous hf
  simpa only [Function.comp_def,e.exp.apply_symm_apply] using h.comp e.exp.symm.continuous

theorem smoothLaw.translate (law : smoothLaw e) (hf : smooth e f) (x : G) :
    ContDiff ℝ ∞ (fun y => f (x * e.exp y)) := by
  have c := ContDiff.comp hf (ContDiff.comp law
    ((contDiff_const (c := e.exp.symm x)).prodMk (contDiff_id (E := L))))
  simpa only [Function.comp_def,ExpChart.product,e.exp.apply_symm_apply,id_eq] using c

theorem smoothLaw.right (law : smoothLaw e) (hf : smooth e f) (x : G) :
    smooth e (fun y => f (y*x)) := by
  have c := ContDiff.comp hf (ContDiff.comp law
    ((contDiff_id (E := L)).prodMk (contDiff_const (c := e.exp.symm x))))
  unfold smooth
  simpa only [Function.comp_def,ExpChart.product,e.exp.apply_symm_apply,id_eq] using c

theorem smoothLaw.pair (law : smoothLaw e) (hf : smooth e f) :
    ContDiff ℝ ∞ (fun t : L × L => f (e.exp t.1 * e.exp t.2)) := by
  simpa only [Function.comp_def,ExpChart.product,e.exp.apply_symm_apply] using
    ContDiff.comp hf law

noncomputable def gradient (e : ExpChart G L) (f : G → E) (x : G) : L →L[ℝ] E :=
  fderiv ℝ (fun y => f (x * e.exp y)) 0

noncomputable def field (e : ExpChart G L) (v : L) (f : G → E) (x : G) :=
  gradient e f x v

theorem smooth.gradient (hf : smooth e f) (law : smoothLaw e) :
    smooth e (Weak.gradient e f) := by
  let a := fun x y : L => f (e.exp x * e.exp y)
  have c : ContDiff ℝ ∞ (Function.uncurry a) := law.pair hf
  exact c.fderiv (g := fun _ => 0) contDiff_const (by simp)

theorem smooth.field (hf : smooth e f) (law : smoothLaw e) (v : L) :
    smooth e (Weak.field e v f) :=
  ContDiff.clm_apply (hf.gradient law) contDiff_const

theorem field_zero (law : smoothLaw e) (hf : smooth e f) (x : G) (v : L) :
    HasDerivAt (fun t : ℝ => f (x * e.exp (t • v))) (field e v f x) 0 := by
  have dv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h := ((law.translate hf x).differentiable (by simp) ((0 : ℝ) • v)).hasFDerivAt
  simpa only [zero_smul,field,gradient,Function.comp_def] using h.comp_hasDerivAt 0 dv

theorem field_line (law : smoothLaw e) (hf : smooth e f) (x : G) (v : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x * e.exp (s • v))) (field e v f (x * e.exp (t • v))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (field_zero law hf (x * e.exp (t • v)) v)
  simpa only [zero_add,zero_smul,e.zero,mul_one,e.line,mul_assoc] using h

end QINilpotent.PaperII.Weak
