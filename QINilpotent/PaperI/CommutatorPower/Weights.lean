module

public import QINilpotent.PaperI.CommutatorPower.Brackets

/-! The ray bound of exponent one over the weight, including both signs. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w)
variable {L : Type*} [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ} (C : CentralFiltration e c)
    [FiniteDimensional ℝ L] (raw : ∀ X, RayPower e w X 1)

include l raw

include C in
theorem Length.ray_weight (i : ℕ) {X : L} (hX : X ∈ series C i) :
    RayPower e w X ((↑(i+1 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨K,hK,hh⟩ := (l.weighted C raw i hX).one
  let a := (↑(i+1 : ℕ) : ℝ)⁻¹
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨K,hK,fun R hr t ht p hp he => ?_⟩
  have hb : |(|t| ^ a)| ≤ R ^ a := by
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg t) ht ha
  have hs := hh _ (Real.one_le_rpow hr ha) _ hb p hp he
  dsimp only [a] at hs
  rw [Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.succ_ne_zero i)] at hs
  rcases le_total 0 t with h | h
  · rwa [abs_of_nonneg h] at hs
  · rwa [abs_of_nonpos h,neg_smul,e.neg,l.inv (Subgroup.mem_top _) _ hp he] at hs

include C in
theorem Length.ray_half {X : L} (hX : X ∈ series C 1) : RayPower e w X (1/2) := by
  convert l.ray_weight C raw 1 hX using 1
  norm_num

end QINilpotent.PaperI.Scaling
