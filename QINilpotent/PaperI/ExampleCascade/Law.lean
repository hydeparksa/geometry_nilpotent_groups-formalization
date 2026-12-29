module

public import QINilpotent.PaperI.ExampleCascade.Frames
public import QINilpotent.PaperI.ExampleLaw.Limit

/-! Passing the finite cocycles to their smooth limit on a stationary ergodic joining. Every based map has the same metric and derivative bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)

structure Law (P : Schedule) where
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  T : System μ
  shift : T.shift = P.act

attribute [instance] Law.prob

theorem law (P : Schedule) : Nonempty (Law P) := by
  obtain ⟨μ,hμ,T,h⟩ := P.twist.exists_system
  exact ⟨⟨μ,T,h⟩⟩

namespace Law
variable {P : Schedule} (L : Law P)


theorem uniform (i : ℕ) : Lattice.Uniform L.μ i :=
  Lattice.uniform (A := P.twist) L.shift (P.block i).surj

noncomputable def family : Family L.T where
  u := P.seq.map
  B := P.seq.limit
  based := P.seq.one
  measurable g := measurable_of_tendsto_metrizable
    (f := fun i s => P.u s i g) (fun i => (P.continuous_u i g).measurable)
    (tendsto_pi_nhds.mpr fun s => P.seq.point s g)
  rule g h s := by
    rw [L.shift]
    exact tendsto_nhds_unique (P.seq.point s _) (((P.seq.point s g).mul
      (P.seq.point (P.act g s) h)).congr (fun i => (P.law s i g h).symm))
  frame := P.seq.limiting
  contact s g v hv := P.seq.horizontal (fun i => P.contact s i g hv)
  jets := P.seq.jets_limit
  K := P.K
  unit := (P.bi (fun _ => Lattice.proj 1) 0).unit
  bi := P.seq.bilip

end Law

end QINilpotent.PaperI.Examples.Pulse
