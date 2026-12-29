module

public import QINilpotent.PaperI.BallCoordinates.Upper

/-! One ray with a moving parameter is a word of length bounded by a fixed multiple of the radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c}

namespace Split
variable (P : Split C)
variable [FiniteDimensional ℝ L]
variable {B : Set G}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem root_word (e : ExpChart G L) (hb : B ∈ 𝓝 (1 : G)) (x : L) :
    ∃ d : ℕ, ∀ᶠ y in 𝓝 x, e.exp y ∈ B^d := by
  have t := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const x
  rw [zero_smul] at t
  have he := (e.exp.continuous.tendsto 0).comp t
  rw [e.zero] at he
  obtain ⟨d,hd,h⟩ := ((eventually_gt_atTop 0).and
    (he.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr hb)))).exists
  have c : Continuous (fun y : L => e.exp ((d:ℝ)⁻¹ • y)) :=
    e.exp.continuous.comp (continuous_const.smul continuous_id)
  refine ⟨d,?_⟩
  filter_upwards [c.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp h)] with y hy
  have hw : e.exp ((d:ℝ)⁻¹ • y) ^ d ∈ B^d := Set.pow_mem_pow hy
  rwa [e.nat_pow,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hd.ne')] at hw

theorem letter (hb : B ∈ 𝓝 (1 : G)) (x : L) :
    ∃ d : ℕ, ∀ᶠ y in 𝓝 x, ∀ n : ℕ, P.atScale n (P.pr 0 y) ∈ B^(d*2^n) := by
  obtain ⟨d,h⟩ := root_word e hb (P.pr 0 x)
  refine ⟨d,?_⟩
  filter_upwards [((P.pr 0).continuous_of_finiteDimensional.tendsto x).eventually h] with y hy n
  rw [atScale,Cocycle.arg,P.dil_pr,zero_add,pow_one,dy,inv_inv,radius,← e.nat_pow,pow_mul]
  exact Set.pow_mem_pow hy

end Split

end QINilpotent.PaperI.Scaling
