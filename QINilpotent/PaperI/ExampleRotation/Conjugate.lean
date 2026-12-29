module

public import QINilpotent.PaperI.ExampleRotation.Group
public import QINilpotent.PaperI.ExampleLaw.Translate

/-! Conjugation by a rotation preserves metric distortion and gives uniform bounds on every left derivative of the transformed frame. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis.Turn
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

open ContinuousLinearMap

variable {u v : H → H} {A : H → FrameMap} {K L : ℝ} {n : ℕ}

theorem compose (hu : Bi e u K) (hv : Bi e v L) : Bi e (u ∘ v) (K*L) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hu.unit hv.unit,fun x y => ?_,
    fun x y => ?_,hu.surj.comp hv.surj⟩
  · rw [mul_assoc]
    exact (hu.upper _ _).trans (mul_le_mul_of_nonneg_left (hv.upper _ _) (zero_le_one.trans hu.unit))
  rw [mul_comm K L,mul_assoc]
  exact (hv.lower _ _).trans (mul_le_mul_of_nonneg_left (hu.lower _ _) (zero_le_one.trans hv.unit))

theorem enlarge (hu : Bi e u K) (h : K ≤ L) : Bi e u L :=
  ⟨hu.unit.trans h,fun x y => (hu.upper x y).trans (mul_le_mul_of_nonneg_right h (nonneg e _)),
    fun x y => (hu.lower x y).trans (mul_le_mul_of_nonneg_right h (nonneg e _)),hu.surj⟩

variable (d : Direction) (b : H)

noncomputable def based (u : H → H) := rot (rev d) ∘ (fun x => (u b)⁻¹ * u (b*x)) ∘ rot d

noncomputable def conjugate (A : H → FrameMap) (g : H) :=
  (mat (rev d)).comp ((A (b * rot d g)).comp (mat d))

theorem based_frame (h : Frame u A) :
    Frame (based d b u) (conjugate d b A) :=
  (frame (rev d)).comp ((h.translate _ _).comp (frame d))

theorem based_bi (h : Bi e u K) : Bi e (based d b u) K := by
  simpa only [one_mul,mul_one] using!
    compose (isometry (rev d)) (compose (translate_bi h (u b)⁻¹ b) (isometry d))

theorem field (h : Field A) : Field (conjugate d b A) :=
  (frame (rev d)).field.bilinear
    (((h.comp (Smooth.left b)).comp (smooth_rot d)).bilinear (frame d).field (compL ℝ V V V))
    (compL ℝ V V V)

theorem jets (h : Field A) (j : Jets n K A) :
    Jets n (2^n * 1 * (2^n * ((2^n * 1)^n * K) * 1)) (conjugate d b A) := by
  have hh := h.comp (Smooth.left b)
  have he := Jets.comp (frame d) hh (j.translate h b) (Jets.const _ (op d)) le_rfl
  have hm := he.bilinear (hh.comp (smooth_rot d)) (frame d).field (Jets.const _ (op d)) contracted
  exact Jets.bilinear (frame (rev d)).field
    ((hh.comp (smooth_rot d)).bilinear (frame d).field (compL ℝ V V V))
    (Jets.const _ (op _)) hm contracted

end QINilpotent.PaperI.Examples.Heis.Turn
