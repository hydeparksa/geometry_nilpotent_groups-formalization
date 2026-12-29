module

public import QINilpotent.PaperI.ExampleHeis.Basic

/-! The logarithm, the exponential product and the single commutator. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

noncomputable def chart : V ≃ₜ H where
  toFun v := ⟨v.1.1,v.1.2,v.2-v.1.1*v.1.2/2⟩
  invFun g := ((g.x,g.y),g.z+g.x*g.y/2)
  left_inv v := by simp
  right_inv g := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem exp_x (v : V) : (chart v).x = v.1.1 := rfl
@[simp] theorem exp_y (v : V) : (chart v).y = v.1.2 := rfl
@[simp] theorem exp_z (v : V) : (chart v).z = v.2-v.1.1*v.1.2/2 := rfl

theorem smooth : ContDiff ℝ ∞ (fun p : V × V => chart.symm (chart p.1 * chart p.2)) := by
  change ContDiff ℝ ∞ (fun p : V × V =>
    ((p.1.1.1+p.2.1.1,p.1.1.2+p.2.1.2),p.1.2-p.1.1.1*p.1.1.2/2+
      (p.2.2-p.2.1.1*p.2.1.2/2)-p.1.1.2*p.2.1.1+(p.1.1.1+p.2.1.1)*(p.1.1.2+p.2.1.2)/2))
  fun_prop

noncomputable def e : ExpChart H V where
  exp := chart
  zero := by ext <;> simp
  line v s t := by ext <;> simp <;> ring
  smooth := smooth.differentiable (by simp) _

noncomputable def X : V := ((1,0),0)
noncomputable def Y : V := ((0,1),0)
noncomputable def Z : V := ((0,0),1)

noncomputable def area (v w : Plane) : ℝ := v.1*w.2-v.2*w.1

theorem Ad (t : ℝ) (v w : V) :
    e.Ad (e.exp (t • v)) w = w + t • (area v.1 w.1 • Z) := by
  apply e.exp.injective
  rw [e.exp_Ad]
  change chart _ * chart _ * (chart _)⁻¹ = chart _
  ext <;> simp [area,Z]; ring

theorem bracket (v w : V) : e.ad v w = area v.1 w.1 • Z := by
  have der := ExpChart.ad_deriv_apply (e := e) smooth v w
  simp only [Ad] at der
  exact der.unique (by simpa using
    ((hasDerivAt_id' (0:ℝ)).smul_const (area v.1 w.1 • Z)).const_add w)

theorem XY : e.ad X Y = Z := by simp [bracket,X,Y,area]

end QINilpotent.PaperI.Examples.Heis
