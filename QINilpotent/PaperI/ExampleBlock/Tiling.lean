module

public import QINilpotent.PaperI.ExampleBlock.Scale

/-! The periodic transformation at scale r is a tiling by strips of width r. A based sample is a translated and rotated copy. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal


namespace Block
variable (B : Block)


noncomputable def index (g : H) := ⌊(scale B.r⁻¹ g).y⌋

noncomputable def tile (g : H) : Tile D :=
  ⟨B.r,B.ge,B.t,B.available,B.r * B.index g,0⟩

theorem height (g h : H) : (B.tile g).height h = (scale B.r⁻¹ h).y - B.index g := by
  rw [Tile.height_eq,scale_y,tile]
  simp only
  have := B.pos
  field_simp

noncomputable def tiling : Tiling D where
  tile := B.tile
  here g := by
    rw [B.height]
    exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  same g h hh := by
    rw [B.height,mem_Ico] at hh
    have he : B.index h = B.index g :=
      Int.floor_eq_iff.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
    rw [tile,tile,he]

theorem phase_eq (g : H) : (B.tile g).phase g = phase (scale B.r⁻¹ g) := by
  apply Prod.ext
  · simp [Tile.phase,Recipe.phase,D,Tile.chart,Tile.edge,tile,phase,index]
    have := B.pos
    field_simp
    ring_nf
    simp
  exact B.height _ _

noncomputable def origin (s : Lattice.Space) := scale B.r (Lattice.rep s)

theorem origin_mul (s : Lattice.Space) (g : H) :
    B.act s g = Lattice.proj (scale B.r⁻¹ (B.origin s * rot B.d g)) := by
  rw [act,Lattice.shift_rep,origin,map_mul,scale_mul,inv_mul_cancel₀ B.pos.ne',scale_one]
  rfl

theorem increment (s : Lattice.Space) (g : H) :
    B.disp (B.act s g) = rot (rev B.d) (B.tiling.increment (B.origin s * rot B.d g)) := by
  rw [disp,B.origin_mul,Recipe.shift,(evaluation (D.moved B.valid)).2,
    (evaluation (D.central_packet.slice B.valid)).2]
  change _ = rot _ (scale B.r (D.shift B.t ((B.tile _).phase _)))
  rw [B.phase_eq]
  rfl

theorem based (s : Lattice.Space) :
    B.base s = Turn.based B.d (B.origin s) B.tiling.map := by
  have hb := B.increment s 1
  rw [B.act_one,map_one,mul_one] at hb
  funext g
  simp only [base,B.increment,hb,Turn.based,Function.comp_apply,Tiling.map_eq,
    mul_inv_rev,map_mul,map_inv,undo,mul_assoc,inv_mul_cancel_left]

end Block

end QINilpotent.PaperI.Examples.Pulse
