module

public import QINilpotent.PaperI.ExampleStrips.Family

/-! Reading a periodic packet on one type. Near an edge every packet vanishes, including in the neighbouring strip. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Strips
open Module Set Filter Topology
open Heis Contact Paths MeasureTheory Cuts Mark Real
open Threshold.Strips (Law)
open scoped RealInnerProductSpace ENNReal NNReal

namespace Pattern
variable (P : Pattern)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E}

noncomputable def read (k : ℕ) (f : Plane → E) (ω : P.L.Ω) :=
  if P.L.k ω = k then f (P.phase ω) else 0

omit [NormedSpace ℝ E] in
theorem read_meas (k : ℕ) [MeasurableSpace E] [BorelSpace E] (h : Continuous f) :
    Measurable (P.read k f) :=
  Measurable.ite (measurableSet_eq_fun P.L.measurable_k measurable_const)
    (h.measurable.comp P.measurable_phase) measurable_const

theorem read_bound (k : ℕ) (h : Strip f) : ∃ C : ℝ, ∀ ω, ‖P.read k f ω‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := Contact.uniform h.period h.flat h.smooth.continuous
  refine ⟨C,fun ω => ?_⟩
  rw [read]
  split
  · exact hb _
  exact (norm_zero.le.trans zero_le_one).trans hC

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem at_origin (ω : P.L.Ω) (g : H) (h : Contact.Periodic f) :
    f ((P.tile ω 1).phase g) =
      f (P.phase ω + (R (P.L.k ω))⁻¹ • (g.x,g.y)) := by
  let z := toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x ω)
  obtain ⟨_,n,hn⟩ := (toIcoMod_eq_iff (by positivity : 0 < 2*π)).mp
    (rfl : toIcoMod (by positivity : 0 < 2*π) 0 (P.L.x ω) = z)
  let r := (R (P.L.k ω))⁻¹
  have he : (P.tile ω 1).phase g = (z+r*g.x,P.L.y ω / R (P.L.k ω) + r*g.y) := by
    ext
    · simp [Tile.phase,Recipe.phase,Waves.strip,Tile.chart,Tile.edge,tile,P.L.one,z,r]
    rw [Tile.phase_y,P.height]
    simp [P.L.one,r,div_eq_inv_mul,mul_add]
  rw [he]
  have hp : Function.Periodic (fun x => f (x,P.L.y ω/R (P.L.k ω)+r*g.y)) (2*π) :=
    fun x => h x _
  rw [show z + r*g.x = P.L.x ω + r*g.x - n • (2*π) by linarith]
  exact hp.sub_zsmul_eq n

theorem near {ω : P.L.Ω} {g : H} (hg : |g.y| < 1/8) (k : ℕ) (h : Strip f) :
    P.read k f (P.L.shift g ω) =
      if P.L.k ω = k then f (P.phase ω + (R k)⁻¹ • (g.x,g.y)) else 0 := by
  have hy : |(1:H).y-g.y| < 1/8 := by simpa using hg
  rw [read,← P.sample h.period]
  by_cases ht : P.tile ω g = P.tile ω 1
  · have hb := congrArg Tile.R ht
    simp only [tile,P.L.one,R,sub_left_inj] at hb
    have hk := Nat.add_right_cancel ((pow_right_strictMono₀
      (by norm_num : (1:ℝ)<2)).injective hb)
    rw [ht,P.at_origin ω g h.period,hk]
    split
    next hs => rw [hs]
    rfl
  have h₁ := h.flat ((P.tile ω g).phase g) ((P.tiling ω).edge hy ht)
  have h₂ := h.flat ((P.tile ω 1).phase g) ((P.tiling ω).margin hy ht)
  change f ((P.tile ω g).phase g) = 0 at h₁
  change f ((P.tile ω 1).phase g) = 0 at h₂
  rw [P.at_origin ω g h.period] at h₂
  rw [h₁,ite_self]
  split
  next hs => rw [← hs,h₂]
  rfl

end Pattern

end QINilpotent.PaperI.Examples.Strips
