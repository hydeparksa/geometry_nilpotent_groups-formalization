module

public import QINilpotent.Common.Lower

/-! The three-dimensional Heisenberg group in contact coordinates, for Paper I §§19–20. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

abbrev Plane := ℝ × ℝ
abbrev V := Plane × ℝ

@[ext]
structure H where
  x : ℝ
  y : ℝ
  z : ℝ

namespace H

def coord : H ≃ V where
  toFun g := ((g.x,g.y),g.z)
  invFun v := ⟨v.1.1,v.1.2,v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance metric : MetricSpace H := MetricSpace.induced coord coord.injective inferInstance

noncomputable instance group : Group H where
  one := ⟨0,0,0⟩
  mul g h := ⟨g.x+h.x,g.y+h.y,g.z+h.z-g.y*h.x⟩
  inv g := ⟨-g.x,-g.y,-g.z-g.y*g.x⟩
  one_mul g := by
    change mk (0+g.x) (0+g.y) (0+g.z-0*g.x) = g
    simp
  mul_one g := by
    change mk (g.x+0) (g.y+0) (g.z+0-g.y*0) = g
    simp
  mul_assoc g h k := by
    change mk ((g.x+h.x)+k.x) ((g.y+h.y)+k.y)
      ((g.z+h.z-g.y*h.x)+k.z-(g.y+h.y)*k.x) =
      mk (g.x+(h.x+k.x)) (g.y+(h.y+k.y)) (g.z+(h.z+k.z-h.y*k.x)-g.y*(h.x+k.x))
    congr 1 <;> ring
  inv_mul_cancel g := by
    change mk (-g.x+g.x) (-g.y+g.y) ((-g.z-g.y*g.x)+g.z-(-g.y)*g.x) = mk 0 0 0
    congr 1 <;> ring

@[simp] theorem one_x : (1:H).x = 0 := rfl
@[simp] theorem one_y : (1:H).y = 0 := rfl
@[simp] theorem one_z : (1:H).z = 0 := rfl
@[simp] theorem mul_x (g h : H) : (g*h).x = g.x+h.x := rfl
@[simp] theorem mul_y (g h : H) : (g*h).y = g.y+h.y := rfl
@[simp] theorem mul_z (g h : H) : (g*h).z = g.z+h.z-g.y*h.x := rfl
@[simp] theorem inv_x (g : H) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : H) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : H) : g⁻¹.z = -g.z-g.y*g.x := rfl

def chart : H ≃ₜ V where
  toEquiv := coord
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_id

@[fun_prop] theorem continuous_x : Continuous x := chart.continuous.fst.fst
@[fun_prop] theorem continuous_y : Continuous y := chart.continuous.fst.snd
@[fun_prop] theorem continuous_z : Continuous z := chart.continuous.snd

@[fun_prop] theorem continuous_mk {A : Type*} [TopologicalSpace A] {u v w : A → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun t => mk (u t) (v t) (w t)) :=
  chart.symm.continuous.comp ((hu.prodMk hv).prodMk hw)

instance topGroup : IsTopologicalGroup H where
  continuous_mul := continuous_mk (by fun_prop) (by fun_prop) (by fun_prop)
  continuous_inv := continuous_mk (by fun_prop) (by fun_prop) (by fun_prop)

end H

end QINilpotent.PaperI.Examples.Heis
