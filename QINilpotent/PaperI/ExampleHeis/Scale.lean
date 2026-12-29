module

public import QINilpotent.PaperI.ExampleHeis.Speed

/-! Left translation and dilations in contact coordinates, including their effect on the left velocity. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

open Paths
noncomputable def scale (r : ℝ) : H →* H where
  toFun g := ⟨r*g.x,r*g.y,r^2*g.z⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring

@[simp] theorem scale_x (r : ℝ) (g : H) : (scale r g).x = r*g.x := rfl
@[simp] theorem scale_y (r : ℝ) (g : H) : (scale r g).y = r*g.y := rfl
@[simp] theorem scale_z (r : ℝ) (g : H) : (scale r g).z = r^2*g.z := rfl

theorem scale_mul (r s : ℝ) (g : H) : scale r (scale s g) = scale (r*s) g := by
  ext <;> simp <;> ring

@[simp] theorem scale_one (g : H) : scale 1 g = g := by ext <;> simp

@[fun_prop] theorem continuous_scale {E : Type*} [TopologicalSpace E] {r : E → ℝ} {a : E → H}
    (hr : Continuous r) (ha : Continuous a) : Continuous (fun x => scale (r x) (a x)) :=
  H.continuous_mk (by fun_prop) (by fun_prop) (by fun_prop)

noncomputable def δ (r : ℝ) (v : V) : V := (r • v.1,r^2*v.2)

theorem δ_mul (r s : ℝ) (v : V) : δ r (δ s v) = δ (r*s) v := by
  ext <;> simp [δ] <;> ring

@[simp] theorem δ_one (v : V) : δ 1 v = v := by simp [δ]

variable {a : ℝ → H} {t : ℝ} {v : V}

theorem scale_speed (h : Speed e a t v) (r : ℝ) :
    Speed e (fun s => scale r (a s)) t (δ r v) := by
  rw [speed_iff] at h ⊢
  obtain ⟨hx,hy,hz⟩ := h
  refine ⟨hx.const_mul r,hy.const_mul r,?_⟩
  convert hz.const_mul (r^2) using 1
  · rfl
  simp [δ]
  ring

theorem translate_speed (h : Speed e a t v) (g : H) :
    Speed e (fun s => g * a s) t v := by
  unfold Speed
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using! h

end QINilpotent.PaperI.Examples.Heis
