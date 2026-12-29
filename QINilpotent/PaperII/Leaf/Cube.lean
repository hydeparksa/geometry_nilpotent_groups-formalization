module

public import QINilpotent.PaperII.Leaf.Transfer
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! A unit parameter cube, translated to any basepoint and
spanned by any ordered tuple, including dependent tuples. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {d : ℕ} {r : ℝ} {x : E}
    {v : Fin (d+1) → E} {i : Fin (d+1)} {j : Fin (d+1) × Bool}

abbrev Box (d : ℕ) := Fin d → ℝ
abbrev Side (d : ℕ) := Fin (d+1) × Bool

noncomputable def cube (d : ℕ) : Measure (Box d) := volume.restrict (Icc 0 1)

instance probCube (d : ℕ) : IsProbabilityMeasure (cube d) where
  measure_univ := by
    rw [cube,Measure.restrict_apply_univ]
    simp [Real.volume_Icc_pi]

noncomputable def frame (v : Fin d → E) : Box d →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i : Box d →L[ℝ] ℝ).smulRight (v i)

theorem frame_apply (v : Fin d → E) (t : Box d) : frame v t = ∑ i, t i • v i := by
  simp [frame]

theorem frame_axis (v : Fin d → E) (i : Fin d) : frame v (Pi.single i 1) = v i := by
  rw [frame_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ n
    rw [Pi.single_eq_of_ne n,zero_smul]
  simp

noncomputable def offset (v : Fin (d+1) → E) (j : Side d) (t : Box d) :=
  frame v (j.1.insertNth (if j.2 then 1 else 0) t)

theorem frame_insert (v : Fin (d+1) → E) (i : Fin (d+1)) (a : ℝ) (t : Box d) :
    frame v (i.insertNth a t) = a • v i + frame (i.removeNth v) t := by
  rw [frame_apply,Fin.sum_univ_succAbove _ i,frame_apply]
  simp [Fin.removeNth]

theorem offset_cont (v : Fin (d+1) → E) (j : Side d) : Continuous (offset v j) := by
  unfold offset
  simp_rw [frame_insert]
  fun_prop

theorem shift (v : Fin (d+1) → E) (i : Fin (d+1)) (t : Box d) :
    offset v (i,true) t - offset v (i,false) t = v i := by
  simp [offset,frame_insert]

noncomputable def sign (i : Fin d) := (-1 : ℝ)^i.val
noncomputable def orientation (j : Side d) := if j.2 then sign j.1 else -sign j.1

theorem orientation_norm (j : Side d) : ‖orientation j‖ = 1 := by
  cases j with | mk i b => cases b <;> simp [orientation,sign]

end QINilpotent.PaperII.Leaf
