module

public import QINilpotent.PaperI.ExampleContact.Field

/-! Differentiating the generating function gives the exact correction for the contact form. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}

theorem identity (t : ℝ) (p : Plane) :
    t*D.central t p = t*D.H (D.location t p) - (D.move t p).1*(D.move t p).2 := by
  simp [central,move]
  ring

theorem dy (ht : |t| < D.δ) {s : ℝ} {a : ℝ → Plane} {v : Plane}
    (h : HasDerivAt a v s) :
    HasDerivAt (fun u => D.move t (a u)) (fderiv ℝ (D.move t) (a s) v) s :=
  (((D.moved ht).smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h)

theorem dz (ht : |t| < D.δ) {s : ℝ} {a : ℝ → Plane} {v : Plane}
    (h : HasDerivAt a v s) :
    HasDerivAt (fun u => t*D.central t (a u))
      (t * D.U (D.location t (a s)) * v.1 + (D.move t (a s)).1 * v.2 -
        (D.move t (a s)).2 * (fderiv ℝ (D.move t) (a s) v).1) s := by
  have hd := D.dy ht h
  let w := fderiv ℝ (D.move t) (a s) v
  have h₁ : HasDerivAt (fun u => (a u).1) v.1 s := h.fst
  have h₂ : HasDerivAt (fun u => (a u).2) v.2 s := h.snd
  have h₃ : HasDerivAt (fun u => (D.move t (a u)).1) w.1 s := hd.fst
  have h₄ : HasDerivAt (fun u => (D.move t (a u)).2) w.2 s := hd.snd
  have hm : HasDerivAt (fun u => D.location t (a u)) (v.1,v.2+w.2) s := by
    refine (h₁.prodMk (h₂.add h₄)).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact Prod.ext rfl (D.y ht (a u)).symm
  have hv := ((D.energy.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hm)
  have he := (hv.const_mul t).sub (h₃.mul h₄)
  simp_rw [D.identity]
  convert he using 1
  · rfl
  change _ = t*(fderiv ℝ D.H (D.location t (a s)) (v.1,v.2+w.2)) -
    (w.1*(D.move t (a s)).2+(D.move t (a s)).1*w.2)
  rw [D.derivative]
  have hr : (D.move t (a s)).1 = t * D.W (D.location t (a s)) := rfl
  rw [hr]
  dsimp only [w]
  ring

end Recipe

end QINilpotent.PaperI.Examples.Contact
