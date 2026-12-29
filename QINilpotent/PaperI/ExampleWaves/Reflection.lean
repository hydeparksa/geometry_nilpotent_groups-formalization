module

public import QINilpotent.PaperI.ExampleWaves.Area

/-! Reflection reverses precisely the first component of the displacement. Its vertical derivative has the same parity. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Contact.Waves
open Module Set Filter Topology
open scoped ContDiff
open Heis (Plane V area)
open Real Metric
open scoped NNReal


theorem even (x y : ℝ) : U (π-x,y) = U (x,y) := by
  simp [U,mul_sub,cos_sub]

theorem odd (x y : ℝ) : W (π-x,y) = -W (x,y) := by
  simp [W,mul_sub,sin_sub,add_comm]

theorem reflect (t x y : ℝ) :
    (strip.move t (π-x,y)).1 = -(strip.move t (x,y)).1 ∧
    (strip.move t (π-x,y)).2 = (strip.move t (x,y)).2 := by
  have he : strip.equation t (π-x,y) = strip.equation t (x,y) := by
    funext z
    simp [Recipe.equation,show strip.U = U from rfl,even]
  have hq : strip.q t (π-x,y) = strip.q t (x,y) := by simp [Recipe.q,he]
  simp [mixed,Recipe.location,hq,odd,even]

theorem reflect_vertical {t : ℝ} (ht : |t| < strip.δ) (x y : ℝ) :
    (fderiv ℝ (strip.move t) (π-x,y) j).2 = (fderiv ℝ (strip.move t) (x,y) j).2 := by
  have eq (s : ℝ) :
      (strip.move t ((π-x,y) + s • j)).2 = (strip.move t ((x,y) + s • j)).2 := by
    simpa [j] using (reflect t x (y+s)).2
  have d := line_derivative (strip.moved ht).smooth (π-x,y) j
  have h : HasDerivAt (fun s : ℝ => (strip.move t ((π-x,y) + s • j)).2)
      (fderiv ℝ (strip.move t) (π-x,y) j).2 0 := d.snd
  simp_rw [eq] at h
  exact h.unique (line_derivative (strip.moved ht).smooth (x,y) j).snd

end QINilpotent.PaperI.Examples.Contact.Waves
