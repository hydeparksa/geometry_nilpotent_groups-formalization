module

public import QINilpotent.PaperI.ExampleContact.Derivative
public import QINilpotent.PaperI.ExampleHeis.Scale

/-! The differential of the contact map in left frames. Its horizontal-to-vertical block vanishes identically. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal
open Paths
namespace Recipe
variable (D : Recipe) {t : ℝ} {p : Plane}
variable {a : ℝ → Heis.H} {s : ℝ} {v : V}

noncomputable def phase (x : ℝ) (g : Heis.H) : Plane := (x+D.α*g.x+D.β*g.z,g.y)

noncomputable def flow (t x : ℝ) (g : Heis.H) := g * D.shift t (D.phase x g)

noncomputable def direction (p : Plane) (v : V) : Plane :=
  (D.β*v.2-D.b p.2*v.1.1,v.1.2)

noncomputable def frame (t : ℝ) (p : Plane) (v : V) : V :=
  (v.1 + fderiv ℝ (D.move t) p (D.direction p v),(1+t*D.β*D.U (D.location t p))*v.2)

theorem phase_speed (h : Speed Heis.e a s v) (x : ℝ) :
    HasDerivAt (fun u => D.phase x (a u)) (D.direction (D.phase x (a s)) v) s := by
  obtain ⟨hx,hy,hz⟩ := Heis.speed_iff.mp h
  have he := (((hx.const_mul D.α).const_add x).add (hz.const_mul D.β)).prodMk hy
  convert he using 1
  · rfl
  ext <;> simp [direction,b,phase]; ring

theorem flow_speed (ht : |t| < D.δ) (x : ℝ) (h : Speed Heis.e a s v) :
    Speed Heis.e (D.flow t x ∘ a) s (D.frame t (D.phase x (a s)) v) := by
  have hp := D.phase_speed h x
  have hw := D.dy ht hp
  have hc := D.dz ht hp
  let p := D.phase x (a s)
  let w := fderiv ℝ (D.move t) p (D.direction p v)
  have h₁ : HasDerivAt (fun u => (D.move t (D.phase x (a u))).1) w.1 s := hw.fst
  have h₂ : HasDerivAt (fun u => (D.move t (D.phase x (a u))).2) w.2 s := hw.snd
  obtain ⟨hx,hy,hz⟩ := Heis.speed_iff.mp h
  apply Heis.speed_iff.mpr
  refine ⟨hx.add h₁,hy.add h₂,?_⟩
  convert ((hz.add hc).sub (hy.mul h₁)) using 1
  · rfl
  change (1+t*D.β*D.U (D.location t p))*v.2 -
    (p.2+(D.move t p).2)*(v.1.1+w.1) =
    (v.2-p.2*v.1.1) + (t*D.U (D.location t p)*(D.direction p v).1 +
      (D.move t p).1*v.1.2-(D.move t p).2*w.1) -
    (v.1.2*(D.move t p).1 + p.2*w.1)
  have he : (D.move t p).2 = t*(D.b p.2 * D.U (D.location t p)) := rfl
  rw [he,direction]
  dsimp only
  ring

end Recipe

end QINilpotent.PaperI.Examples.Contact
