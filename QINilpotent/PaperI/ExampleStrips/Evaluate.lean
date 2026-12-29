module

public import QINilpotent.PaperI.ExampleStrips.Tiling

/-! An evaluation anywhere on a sample map reads the strip at the translated sample. This holds for every periodic strip function. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def phase (ω : P.L.Ω) : Plane :=
  (P.L.x ω,P.L.y ω / R (P.L.k ω))

theorem measurable_phase : Measurable P.phase :=
  P.L.measurable_x.prodMk (P.L.measurable_y.div
    ((measurable_of_countable R).comp P.L.measurable_k))

theorem sample {E : Type} {f : Plane → E} (h : Contact.Periodic f) (ω : P.L.Ω) (g : H) :
    f ((P.tile ω g).phase g) = f (P.phase (P.L.shift g ω)) := by
  let v := P.L.shift g ω
  let r := R (P.L.k v)
  have he : (P.tile ω g).phase g =
      (toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x v - g.x/r) + g.x/r,P.L.y v/r) := by
    ext
    · simp [Tile.phase,Recipe.phase,Waves.strip,Tile.chart,Tile.edge,tile,v,r,div_eq_inv_mul]
    rw [Tile.phase_y,P.height]
    simp [v,r]
  rw [he]
  obtain ⟨_,n,hn⟩ := (toIcoMod_eq_iff (by positivity : 0 < 2*π)).mp
    (rfl : toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x v - g.x/r) = _)
  have hp : Function.Periodic (fun x => f (x,P.L.y v/r)) (2*π) := fun x => h x _
  rw [show toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x v - g.x/r) + g.x/r =
      P.L.x v - n • (2*π) by linarith]
  exact hp.sub_zsmul_eq n

noncomputable def displacement (ω : P.L.Ω) : H :=
  Heis.scale (R (P.L.k ω)) (Waves.strip.shift (P.t (P.L.k ω)) (P.phase ω))

theorem increment (ω : P.L.Ω) (g : H) :
    (P.tiling ω).increment g = P.displacement (P.L.shift g ω) := by
  let k := P.L.k (P.L.shift g ω)
  change Heis.scale (R k) (Waves.strip.shift (P.t k) ((P.tile ω g).phase g)) = _
  rw [Recipe.shift,P.sample (Waves.strip.moved (P.valid k)).period,
    P.sample (Waves.strip.central_packet.period _ (P.valid k))]
  rfl

theorem meas : Measurable P.displacement := by
  let f (k : ℕ) (p : Plane) := Heis.scale (R k) (Waves.strip.shift (P.t k) p)
  have hc (k : ℕ) : Continuous (f k) := by
    have hh := (Waves.strip.moved (P.valid k)).smooth.continuous
    have hd := (Waves.strip.central_packet.slice (P.valid k)).smooth.continuous
    exact (Smooth.scale _).cont.comp (H.continuous_mk hh.fst hh.snd (continuous_const.mul hd))
  have hh : Measurable (Function.uncurry (fun p k => f k p)) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun _ => measurable_of_countable _)
  exact hh.comp (P.measurable_phase.prodMk P.L.measurable_k)

end Pattern

end QINilpotent.PaperI.Examples.Strips
