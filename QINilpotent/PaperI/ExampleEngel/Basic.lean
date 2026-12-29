module

public import QINilpotent.PaperI.ExampleHeis.Chart

/-! The central product of the Engel group with a Heisenberg plane, in semidirect product coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

abbrev L := (Plane × Plane) × Plane

@[ext]
structure G where
  x : ℝ
  y : ℝ
  v : Plane
  w : ℝ
  z : ℝ

namespace G

def coord : G ≃ L where
  toFun g := (((g.x,g.y),g.v),(g.w,g.z))
  invFun v := ⟨v.1.1.1,v.1.1.2,v.1.2,v.2.1,v.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance topology : TopologicalSpace G := TopologicalSpace.induced coord inferInstance

def chart : G ≃ₜ L where
  toEquiv := coord
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    exact continuous_id

@[fun_prop] theorem continuous_x : Continuous x := chart.continuous.fst.fst.fst
@[fun_prop] theorem continuous_y : Continuous y := chart.continuous.fst.fst.snd
@[fun_prop] theorem continuous_v : Continuous v := chart.continuous.fst.snd
@[fun_prop] theorem continuous_w : Continuous w := chart.continuous.snd.fst
@[fun_prop] theorem continuous_z : Continuous z := chart.continuous.snd.snd

@[fun_prop] theorem continuous_mk {A : Type*} [TopologicalSpace A] {x y w z : A → ℝ} {v : A → Plane}
    (hx : Continuous x) (hy : Continuous y) (hv : Continuous v) (hw : Continuous w) (hz : Continuous z) :
    Continuous (fun t => mk (x t) (y t) (v t) (w t) (z t)) :=
  chart.symm.continuous.comp (((hx.prodMk hy).prodMk hv).prodMk (hw.prodMk hz))

noncomputable def mul (g h : G) : G :=
  ⟨g.x+h.x,g.y+h.y,g.v+h.v,g.w+h.w+g.x*h.y,
    g.z+h.z+g.x*h.w+g.x^2*h.y/2+area g.v h.v/2⟩

noncomputable def inv (g : G) : G :=
  ⟨-g.x,-g.y,-g.v,-g.w+g.x*g.y,-g.z+g.x*g.w-g.x^2*g.y/2⟩

noncomputable instance group : Group G where
  one := ⟨0,0,0,0,0⟩
  mul := mul
  inv := inv
  one_mul g := by change mul ⟨0,0,0,0,0⟩ g = g; simp [mul,area]
  mul_one g := by change mul g ⟨0,0,0,0,0⟩ = g; simp [mul,area]
  mul_assoc g h k := by
    change mul (mul g h) k = mul g (mul h k)
    ext <;> simp [mul,area] <;> ring
  inv_mul_cancel g := by
    change mul (inv g) g = ⟨0,0,0,0,0⟩
    ext <;> simp [mul,inv,area]; ring

instance topGroup : IsTopologicalGroup G where
  continuous_mul := by
    change Continuous (fun p : G × G => mul p.1 p.2)
    unfold mul area
    fun_prop
  continuous_inv := by
    change Continuous inv
    unfold inv
    fun_prop

end G

end QINilpotent.PaperI.Examples.Engel
