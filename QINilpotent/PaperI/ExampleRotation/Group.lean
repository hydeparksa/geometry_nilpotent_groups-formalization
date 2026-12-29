module

public import QINilpotent.PaperI.ExampleRotation.Matrix

/-! Rotations in Heisenberg coordinates. They act by isometries on left velocities and fix the centre pointwise. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis.Turn
open Module Set Filter Topology
open scoped ContDiff
open Paths
open scoped NNReal

variable (d : Direction)

theorem product (x y : H) :
    e.exp.symm (x*y) = ((e.exp.symm x).1 + (e.exp.symm y).1,
      (e.exp.symm x).2 + (e.exp.symm y).2 +
      area (e.exp.symm x).1 (e.exp.symm y).1 / 2) := by
  ext <;> simp [e,chart,area]
  ring

noncomputable def rot : H →* H where
  toFun g := e.exp (mat d (e.exp.symm g))
  map_one' := by rw [e.exp.symm_apply_eq.mpr e.zero.symm,map_zero,e.zero]
  map_mul' x y := by
    apply e.exp.symm.injective
    simp only [product,e.exp.symm_apply_apply,mat_apply,map_add,det]

@[simp] theorem rotate (v : V) : rot d (e.exp v) = e.exp (mat d v) := by
  change e.exp (mat d (e.exp.symm (e.exp v))) = _
  rw [e.exp.symm_apply_apply]

@[simp] theorem logarithm (g : H) : e.exp.symm (rot d g) = mat d (e.exp.symm g) :=
  e.exp.symm_apply_apply _

@[simp] theorem undo (g : H) : rot (rev d) (rot d g) = g := by
  apply e.exp.symm.injective
  simp

@[simp] theorem rotates_Z (t : ℝ) : rot d (e.exp (t • Z)) = e.exp (t • Z) := by
  rw [rotate,map_smul,show mat d Z = Z by simp [mat_apply,Z]; exact map_zero _]

theorem horizontal (g : H) : ((rot d g).x,(rot d g).y) = linear d (g.x,g.y) :=
  congrArg Prod.fst (logarithm d g)

theorem smooth_rot : Smooth (rot d) := by
  rw [smooth_iff]
  simpa only [rotate,e.exp.symm_apply_apply] using (mat d).contDiff (n := ∞)

@[fun_prop] theorem continuous_rot : Continuous (rot d) := (smooth_rot d).cont

theorem speed {γ : ℝ → H} {t v} (h : Speed e γ t v) :
    Speed e (rot d ∘ γ) t (mat d v) := by
  unfold Speed at *
  simpa only [Function.comp_def,← map_inv,← map_mul,logarithm] using!
    (mat d).hasFDerivAt.comp_hasDerivAt t h

theorem frame : Frame (rot d) (fun _ => mat d) :=
  ⟨smooth_rot d,contDiff_const,fun h => speed d h⟩

theorem isometry : Bi e (rot d) 1 :=
  Paths.bi e smooth le_rfl (continuous_rot d) (continuous_rot (rev d))
    (fun _ _ _ h => ⟨_,speed d h,by simp⟩)
    (fun _ _ _ h => ⟨_,speed (rev d) h,by simp⟩)
    (undo d) (fun x => by simpa using undo (rev d) x)

end QINilpotent.PaperI.Examples.Heis.Turn
