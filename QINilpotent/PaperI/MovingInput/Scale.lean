module

public import QINilpotent.PaperI.MovingError.Telescope
public import QINilpotent.PaperI.WordRates.Letters
public import QINilpotent.PaperI.ConeIdentification.Iso

/-! Ordinary displacements of the projected words have linear size, uniformly under rebasing. -/
@[expose] public section
namespace QINilpotent.PaperI.Moving
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Geometry Metric
open scoped NNReal

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    {e : ExpChart G L} {c : ℕ} {C : CentralFiltration e c} (P : Split C)
variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
variable {X W V : Type*} [Group X] [MetricSpace X] [IsTopologicalGroup X] [IsIsometricSMul X X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {a : ExpChart X W} {i : V →ₗ[ℝ] W} {δ : Dilations X} {n : ℕ}
    (S : Stratified a δ i n)

variable {ρ : X →* G} (hc : Continuous ρ)
attribute [local instance] gradedMetric graded_left

include hc in
theorem word_extent :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ w, extent P (ρ (wordPoint S w)) ≤ B * (wordCost w + 1) := by
  obtain ⟨K,hK,hw⟩ := word_compact S
  obtain ⟨B,hB,h⟩ := extent_upper P ((hK.image hc).insert (1:G)) (mem_insert _ _)
  refine ⟨B,hB.le,fun w => ?_⟩
  let k := ⌊wordCost w⌋₊+1
  have hn : wordCost w ≤ k := by
    simpa only [k,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one (wordCost w)).le
  have hg : ρ (wordPoint S w) ∈ (ρ '' K)^k := by
    rw [← Set.image_pow]
    exact mem_image_of_mem _ (hw _ (Nat.succ_pos _) _ hn)
  refine (h k _ (Set.pow_subset_pow (subset_insert _ _) (mem_insert _ _) le_rfl hg)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hB.le
  simpa only [k,Nat.cast_add,Nat.cast_one,add_le_add_iff_right] using Nat.floor_le (cost_nonneg w)

include hc in
theorem displaced (A : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : G → H},
      (∀ g h, Controls P Q A (g⁻¹*h) ((f g)⁻¹*f h)) →
      ∀ g w, extent Q ((f g)⁻¹ * f (g * ρ (wordPoint S w))) ≤ B * (wordCost w + 1) := by
  obtain ⟨L,hL,h⟩ := word_extent P S hc
  refine ⟨A*(L+1),by positivity,?_⟩
  intro f hf g w
  have he := hf g (g * ρ (wordPoint S w))
  rw [inv_mul_cancel_left] at he
  refine le_trans he ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [h w,cost_nonneg w]) A.coe_nonneg

end QINilpotent.PaperI.Moving
