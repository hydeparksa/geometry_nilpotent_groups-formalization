module

public import QINilpotent.PaperI.WeightedRay.Source

/-! A linear reading killing the next layer recovers its leading term under the same change of scale. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {c : ℕ}
    {C : CentralFiltration e c} (P : Split C) {j : ℕ} {x : L}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (q : L →ₗ[ℝ] Z) (kills : ∀ y ∈ series C (j+1), q y = 0)

noncomputable def lowerReading (j : ℕ) (s : ℝ) (x : L) :=
  q (P.weights (fun k => s^(j-k)) x)

include kills in
theorem lowerReading_zero (x : L) : lowerReading P q j 0 x = q (P.pr j x) := by
  apply sub_eq_zero.mp
  rw [lowerReading,← map_sub]
  apply kills
  rw [P.mem_iff]
  intro k hk
  rw [map_sub,P.pr_weights]
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|h
  · rw [tsub_self,pow_zero,one_smul,P.pr_pr,sub_self]
  · rw [P.pr_ne h.ne,zero_pow (by omega : j-k ≠ 0),zero_smul,sub_self]

include kills in
theorem lowerReading_dil (s : ℝ) (x : L) :
    lowerReading P q j s (P.dil s x) = s^(j+1) • q x := by
  apply sub_eq_zero.mp
  rw [lowerReading,← map_smul,← map_sub]
  apply kills
  rw [P.mem_iff]
  intro k hk
  rw [map_sub,P.pr_weights,P.pr_dil,smul_smul,← pow_add,
    show j-k+(k+1) = j+1 by omega,map_smul,sub_self]

theorem lowerReading_continuous [FiniteDimensional ℝ L] (j : ℕ) :
    Continuous (fun z : ℝ × L => lowerReading P q j z.1 z.2) := by
  apply q.continuous_of_finiteDimensional.comp
    (f := fun z : ℝ × L => P.weights (fun k => z.1^(j-k)) z.2)
  simp only [P.weights_eq]
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_fst.pow _).smul ((P.pr _).continuous_of_finiteDimensional.comp continuous_snd)

end QINilpotent.PaperI.Geometry
