module

public import QINilpotent.PaperI.ExampleStrips.Evaluate
public import QINilpotent.PaperI.ExampleLaw.Translate
public import QINilpotent.PaperI.ExampleJets.Tiles

/-! The lifted contact cocycle has the same displacement on the horizontal plane as the strip map, and vertical speed one. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

noncomputable def based (ω : P.L.Ω) (g : H) :=
  (P.displacement ω)⁻¹ * (P.tiling ω).map g

theorem based_eq (ω : P.L.Ω) (g : H) :
    P.based ω g = (P.displacement ω)⁻¹ * (g * P.displacement (P.L.shift g ω)) := by
  rw [based,Tiling.map_eq,P.increment]

theorem basis_frame (ω : P.L.Ω) :
    Frame (P.based ω) (P.tiling ω).frame := by
  have hh : Frame (P.tiling ω).map (P.tiling ω).frame :=
    ⟨(P.tiling ω).smooth,(P.tiling ω).field_frame,fun h => (P.tiling ω).speed h⟩
  simpa only [one_mul,based] using! hh.translate (P.displacement ω)⁻¹ 1

theorem bilip (ω : P.L.Ω) :
    Bi e (P.based ω) (Waves.strip.factor Waves.strip.time) := by
  simpa only [one_mul,based] using!
    translate_bi (P.tiling ω).uniform (P.displacement ω)⁻¹ 1

theorem vertical (ω : P.L.Ω) (g : H) (v : V) :
    ((P.tiling ω).frame g v).2 = v.2 := by
  rw [Tiling.frame,Tile.frame_apply,Tile.response,Recipe.response_apply]
  simp [Waves.strip]

noncomputable def family : Family P.T where
  u := P.based
  B ω := (P.tiling ω).frame
  based ω := by simp [P.based_eq,P.L.one]
  measurable g := by
    simp only [P.based_eq]
    exact P.meas.inv.mul (measurable_const.mul (P.meas.comp (P.L.mp g).measurable))
  rule g h ω := by
    change P.based ω (g*h) = _ * P.based (P.L.shift g ω) h
    simp [P.based_eq,P.L.mul,mul_assoc]
  frame := P.basis_frame
  contact ω g v h := (P.vertical ω g v).trans h
  jets m := by
    obtain ⟨a,ha,w⟩ := Tiling.jets_frame Waves.strip m
    exact ⟨a,ha,fun ω => w _⟩
  K := Waves.strip.factor Waves.strip.time
  unit := Waves.strip.factor_one _
  bi := P.bilip

theorem jet (ω : P.L.Ω) (v : V) :
    (P.family.B ω 1 v).1 - v.1 =
      fderiv ℝ (Waves.strip.move (P.t (P.L.k ω))) (P.phase ω) v.1 := by
  let k := P.L.k ω
  have h := P.sample (Waves.strip.packet.diff.period _ (P.valid k)) ω 1
  rw [P.L.one] at h
  change ((P.tile ω 1).frame 1 v).1 - v.1 = _
  rw [Tile.frame_apply,Tile.response,Recipe.response_apply,Prod.fst_add,Prod.smul_fst,
    add_sub_cancel_left,Waves.dmove (P.valid _)]
  have he : (P.tile ω 1).t = P.t k := by simp [tile,k,P.L.one]
  have hr : Waves.strip.ray (P.tile ω 1).R⁻¹ ((P.tile ω 1).phase 1) v = v.1 := by
    simp [Recipe.ray_apply,Recipe.b,Waves.strip]
  rw [he,hr,h]
  rfl

end Pattern

end QINilpotent.PaperI.Examples.Strips
