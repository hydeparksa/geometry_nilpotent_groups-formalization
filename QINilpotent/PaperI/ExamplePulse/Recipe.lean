module

public import QINilpotent.PaperI.ExampleWaves.Average
public import QINilpotent.PaperI.ExampleRotation.Conjugate
public import QINilpotent.PaperI.ExampleLattice.Average
public import QINilpotent.PaperI.ExampleJets.Tiles

/-! A single central harmonic on the unit strip. Its implicit generating function gives an exact contact transformation with the prescribed first variation. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

noncomputable def energy (p : Plane) := A p.2 * sin p.1
noncomputable def first (p : Plane) := A p.2 * cos p.1
noncomputable def second (p : Plane) := deriv A p.2 * sin p.1

theorem h_energy : Strip energy := by
  refine ⟨by unfold energy; fun_prop,fun x y => by simp [energy],fun p hp => ?_⟩
  simp [energy,(Waves.flat hp).1]

theorem h_first : Strip first := by
  refine ⟨by unfold first; fun_prop,fun x y => by simp [first],fun p hp => ?_⟩
  simp [first,(Waves.flat hp).1]

theorem h_second : Strip second := by
  refine ⟨by unfold second; fun_prop,fun x y => by simp [second],fun p hp => ?_⟩
  simp [second,(Waves.flat hp).2.1]

theorem gradient (p v : Plane) :
    fderiv ℝ energy p v = first p * v.1 + second p * v.2 := by
  have x := Waves.x_derivative p v
  have y := Waves.y_derivative p v
  have a := (smoothA.differentiable (by simp) _).hasDerivAt.comp 0 y
  have h := (Waves.line_derivative h_energy.smooth p v).unique (a.mul x.sin)
  simp only [Function.comp_apply,zero_smul,add_zero] at h
  rw [h]
  unfold first second
  ring

noncomputable def D : Recipe := ⟨0,2*π,energy,first,second,h_energy,h_first,h_second,gradient⟩

theorem initial (p : Plane) :
    D.field 0 p = (deriv A p.2 * sin p.1,2*π*p.2*(A p.2 * cos p.1)) := by
  rw [D.zero]
  simp [Recipe.b,D,first,second]

theorem reverse (p : Plane) : D.field 0 (p.1+π,p.2) = - D.field 0 p := by
  rw [initial,initial]
  simp

end QINilpotent.PaperI.Examples.Pulse
