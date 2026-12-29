module

public import QINilpotent.PaperI.ExampleHeis.Ordinary
public import QINilpotent.PaperI.ExampleMetric.Bi

/-! The left speed of a Heisenberg curve in raw contact coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Heis
open Module Set Filter Topology
open scoped ContDiff

open Paths
variable {a : ℝ → H} {t : ℝ} {v : V}

theorem log_contact (g h : H) :
    e.exp.symm (g⁻¹*h) = ((h.x-g.x,h.y-g.y),
      h.z-g.z+g.y*(h.x-g.x)+(h.x-g.x)*(h.y-g.y)/2) := by
  change (((g⁻¹*h).x,(g⁻¹*h).y),(g⁻¹*h).z+(g⁻¹*h).x*(g⁻¹*h).y/2) = _
  ext <;> simp <;> ring

def ContactSpeed (a : ℝ → H) (t : ℝ) (v : V) :=
  HasDerivAt (fun s => (a s).x) v.1.1 t ∧
  HasDerivAt (fun s => (a s).y) v.1.2 t ∧
  HasDerivAt (fun s => (a s).z) (v.2-(a t).y*v.1.1) t

theorem speed_iff : Speed e a t v ↔ ContactSpeed a t v := by
  unfold Speed ContactSpeed
  simp only [log_contact]
  let x := fun s => (a s).x-(a t).x
  let y := fun s => (a s).y-(a t).y
  have aux (hx : HasDerivAt x v.1.1 t) (hy : HasDerivAt y v.1.2 t) :
      HasDerivAt (fun s => x s*y s/2) 0 t := by
    simpa [x,y] using ((hx.mul hy).div_const 2)
  constructor
  · intro h
    have hx : HasDerivAt x v.1.1 t := h.fst.fst
    have hy : HasDerivAt y v.1.2 t := h.fst.snd
    have hz : HasDerivAt (fun s => (a s).z-(a t).z+(a t).y*x s+x s*y s/2) v.2 t := h.snd
    refine ⟨by simpa [x] using hx.add_const (a t).x,by simpa [y] using hy.add_const (a t).y,?_⟩
    simpa using! (((hz.sub (aux hx hy)).sub (hx.const_mul (a t).y)).add_const (a t).z)
  rintro ⟨hx,hy,hz⟩
  have h₁ := hx.sub_const (a t).x
  have h₂ := hy.sub_const (a t).y
  have h₃ := ((hz.sub_const (a t).z).add (h₁.const_mul (a t).y)).add (aux h₁ h₂)
  simpa [x,y] using! (h₁.prodMk h₂).prodMk h₃

end QINilpotent.PaperI.Examples.Heis
