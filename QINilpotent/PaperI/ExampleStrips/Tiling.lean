module

public import QINilpotent.PaperI.ExampleStrips.Widths

/-! Stationary tilings of the plane. The lower edge and angular offset are constant throughout a strip. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

structure Pattern where
  L : Law R
  t : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ t i
  small : ∀ i, t i ≤ Waves.strip.time

namespace Pattern
variable (P : Pattern)

noncomputable def T : System P.L.μ :=
  ⟨P.L.S,P.L.shift,P.L.mp,P.L.one,P.L.mul,P.L.acts,P.L.strong,P.L.stationary⟩

theorem tiny (i : ℕ) : |P.t i| ≤ Waves.strip.time := (abs_of_nonneg (P.nonneg _)).le.trans (P.small _)
theorem valid (i : ℕ) : |P.t i| < Waves.strip.δ :=
  Waves.strip.valid ((P.tiny i).trans Waves.strip.time_le)

noncomputable def tile (ω : P.L.Ω) (g : H) : Tile Waves.strip :=
  let v := P.L.shift g ω
  let k := P.L.k v
  ⟨R k,ge _,P.t k,P.tiny _,g.y-P.L.y v,
    toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x v - g.x / R k)⟩

theorem height (ω : P.L.Ω) (g h : H) :
    (P.tile ω g).height h =
      (P.L.y (P.L.shift g ω)+(g⁻¹*h).y)/R (P.L.k (P.L.shift g ω)) := by
  rw [Tile.height_eq]
  simp only [tile,H.mul_y,H.inv_y]
  ring

theorem inside (ω : P.L.Ω) (g h : H) :
    (P.tile ω g).height h ∈ Ico (0:ℝ) 1 ↔
      P.L.y (P.L.shift g ω)+(g⁻¹*h).y ∈ Ico 0 (R (P.L.k (P.L.shift g ω))) := by
  rw [P.height,mem_Ico,mem_Ico,le_div_iff₀ (pos _),div_lt_iff₀ (pos _),zero_mul,one_mul]

theorem same {ω : P.L.Ω} {g h : H} (hh : (P.tile ω g).height h ∈ Ico (0:ℝ) 1) :
    P.tile ω h = P.tile ω g := by
  have he := P.L.same _ _ ((P.inside _ _ _).mp hh)
  rw [← P.L.mul,mul_inv_cancel_left] at he
  obtain ⟨hk,hy,n,hn⟩ := he
  have y : h.y - P.L.y (P.L.shift h ω) = g.y - P.L.y (P.L.shift g ω) := by
    rw [hy,H.mul_y,H.inv_y]; ring
  have x : P.L.x (P.L.shift h ω) - h.x / R (P.L.k (P.L.shift g ω)) =
      (P.L.x (P.L.shift g ω)-g.x/R (P.L.k (P.L.shift g ω))) + n • (2*π) := by
    rw [hn,H.mul_x,H.inv_x,zsmul_eq_mul]; ring
  simp only [tile,hk,y,x,toIcoMod_add_zsmul]

noncomputable def tiling (ω : P.L.Ω) : Tiling Waves.strip where
  tile := P.tile ω
  here g := (P.inside ω g g).mpr (by simpa using P.L.here (P.L.shift g ω))
  same _ _ := P.same

end Pattern

end QINilpotent.PaperI.Examples.Strips
