module

public import QINilpotent.PaperI.ExampleEngel.Basic

/-! Exponential coordinates for the central product. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

theorem G.mul_def (g h : G) : g*h = G.mul g h := rfl
theorem G.inv_def (g : G) : g⁻¹ = G.inv g := rfl
theorem G.one_def : (1:G) = ⟨0,0,0,0,0⟩ := rfl

noncomputable def exp (v : L) : G :=
  ⟨v.1.1.1,v.1.1.2,v.1.2,v.2.1+v.1.1.1*v.1.1.2/2,
    v.2.2+v.1.1.1*v.2.1/2+v.1.1.1^2*v.1.1.2/6⟩

noncomputable def log (g : G) : L :=
  (((g.x,g.y),g.v),(g.w-g.x*g.y/2,g.z-g.x*g.w/2+g.x^2*g.y/12))

noncomputable def chart : L ≃ₜ G where
  toFun := exp
  invFun := log
  left_inv v := by ext <;> simp [exp,log]; ring
  right_inv g := by ext <;> simp [exp,log]; ring
  continuous_toFun := by unfold exp; fun_prop
  continuous_invFun := by unfold log; fun_prop

theorem smooth : ContDiff ℝ ∞ (fun p : L × L => log (exp p.1 * exp p.2)) := by
  simp only [G.mul_def,G.mul,exp,log,area]
  fun_prop

noncomputable def e : ExpChart G L where
  exp := chart
  zero := by change exp 0 = 1; simp [exp,G.one_def]
  line v s t := by
    change exp _ = exp _ * exp _
    ext <;> simp [exp,G.mul_def,G.mul,area] <;> ring
  smooth := smooth.differentiable (by simp) _

noncomputable def X : L := (((1,0),0),0)
noncomputable def Y : L := (((0,1),0),0)
noncomputable def A : L := ((0,(1,0)),0)
noncomputable def B : L := ((0,(0,1)),0)
noncomputable def W : L := (0,(1,0))
noncomputable def Z : L := (0,(0,1))

end QINilpotent.PaperI.Examples.Engel
