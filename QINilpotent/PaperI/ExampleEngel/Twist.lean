module

public import QINilpotent.PaperI.ExampleEngel.Obstruction
public import QINilpotent.PaperI.ExampleTwist.Derivatives
public import QINilpotent.PaperI.ExampleMetric.Bi

/-! Lifting the radial twist. The extra central coordinate removes the area defect from the differential in left frames. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Engel
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane area)

open Paths
noncomputable def F (r : ℝ) (g : G) : G :=
  ⟨g.x,g.y,Twist.f r g.v,g.w,g.z+Twist.k r g.v⟩

theorem inverse (r : ℝ) : Function.LeftInverse (F (-r)) (F r) := by
  intro g
  obtain ⟨hf,hk⟩ := Twist.inverse r g.v
  simp [F,hf,hk]

theorem cont (r : ℝ) : Continuous (F r) :=
  G.continuous_mk G.continuous_x G.continuous_y ((Twist.smooth_f r).continuous.comp G.continuous_v)
    G.continuous_w (G.continuous_z.add ((Twist.smooth_k r).continuous.comp G.continuous_v))

theorem smooth_F (r : ℝ) : ContDiff ℝ ∞ (fun v => e.exp.symm (F r (e.exp v))) := by
  change ContDiff ℝ ∞ (fun v => log (F r (exp v)))
  simp only [log,F,exp]
  have := Twist.smooth_f r
  have := Twist.smooth_k r
  fun_prop

theorem increment (r : ℝ) (g h : G) :
    let a := e.exp.symm (g⁻¹*h)
    let v := Twist.f r g.v
    let w := Twist.f r h.v
    e.exp.symm ((F r g)⁻¹*F r h) =
      ((a.1.1,w-v),(a.2.1,a.2.2+(Twist.k r h.v-Twist.k r g.v) -
        (area v w-area g.v h.v)/2)) := by
  change log _ = (( (log _).1.1,_),((log _).2.1,(log _).2.2+_-_))
  ext <;> simp [F,log,G.mul_def,G.inv_def,G.mul,G.inv,area] <;> ring

noncomputable def frame (r : ℝ) (g : G) (v : L) : L :=
  ((v.1.1,fderiv ℝ (Twist.f r) g.v v.1.2),v.2)

theorem speed_v {γ : ℝ → G} {t : ℝ} {v : L} (h : Speed e γ t v) :
    HasDerivAt (fun s => (γ s).v) v.1.2 t := by
  have d : HasDerivAt (fun s => -(γ t).v+(γ s).v) v.1.2 t := h.fst.snd
  simpa using d.const_add (γ t).v

theorem speed_area {x : ℝ → Plane} {t : ℝ} {w : Plane} (hx : HasDerivAt x w t) :
    HasDerivAt (fun s => area (x t) (x s)) (area (x t) w) t := by
  have a : HasDerivAt (fun s => (x s).1) w.1 t := hx.fst
  have b : HasDerivAt (fun s => (x s).2) w.2 t := hx.snd
  exact (b.const_mul (x t).1).sub (a.const_mul (x t).2)

theorem speed {γ : ℝ → G} {t : ℝ} {v : L} (r : ℝ) (h : Speed e γ t v) :
    Speed e (F r ∘ γ) t (frame r (γ t) v) := by
  have d := speed_v h
  unfold Speed at h
  have df := ((Twist.smooth_f r).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t d
  have dk := Twist.contact r d
  have a := (speed_area df).sub (speed_area d)
  let b s := e.exp.symm ((γ t)⁻¹ * γ s)
  have h₁ : HasDerivAt (fun s => (b s).1.1) v.1.1 t := h.fst.fst
  have h₂ : HasDerivAt (fun s => (b s).2.1) v.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (b s).2.2) v.2.2 t := h.snd.snd
  have z := (h₃.add (dk.sub_const (Twist.k r (γ t).v))).sub (a.div_const 2)
  have hh := (h₁.prodMk (df.sub_const (Twist.f r (γ t).v))).prodMk (h₂.prodMk z)
  unfold Speed
  simp only [Function.comp_apply,increment]
  simpa [frame,Function.comp_def] using! hh

end QINilpotent.PaperI.Examples.Engel
