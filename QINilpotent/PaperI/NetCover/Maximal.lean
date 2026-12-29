module

public import QINilpotent.PaperI.NetCover.Separated

/-! Choose centres inside the parameter set. No closedness of the constraints or injectivity of the parametrisation is needed. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set I} {f : I → E} {δ R : ℝ}

theorem parameter_cover (hδ : 0 < δ) (hR : 0 < R) (bound : ∀ i ∈ S, ‖f i‖ ≤ R) :
    ∃ J : Finset I, (J : Set I) ⊆ S ∧ (J.card : ℝ) ≤ ((δ+R)/δ) ^ finrank ℝ E ∧
      ∀ i ∈ S, ∃ j ∈ J, dist (f i) (f j) ≤ δ + δ := by
  classical
  let possible := fun k : ℕ => ∃ J : Finset I, J.card = k ∧ (J : Set I) ⊆ S ∧
    ∀ i ∈ J, ∀ j ∈ J, i ≠ j → δ + δ ≤ dist (f i) (f j)
  let M := ⌊((δ+R)/δ)^finrank ℝ E⌋₊
  let k := Nat.findGreatest possible M
  have empty : possible 0 := ⟨∅,by simp⟩
  have best : possible k := Nat.findGreatest_spec (Nat.zero_le M) empty
  obtain ⟨J,hk,hJ,sep⟩ := best
  refine ⟨J,hJ,separated_card hδ hR (fun j hj => bound j (hJ hj)) sep,fun i hi => ?_⟩
  by_contra! h
  have out : i ∉ J := fun hj => by
    have := h i hj
    rw [dist_self] at this
    linarith
  have sub : (↑(insert i J) : Set I) ⊆ S := by
    rw [Finset.coe_insert]
    exact insert_subset hi hJ
  have add : ∀ u ∈ insert i J, ∀ v ∈ insert i J, u ≠ v → δ + δ ≤ dist (f u) (f v) := by
    intro u hu v hv ne
    rcases Finset.mem_insert.mp hu with rfl|hJu
    · exact (h v ((Finset.mem_insert.mp hv).resolve_left ne.symm)).le
    rcases Finset.mem_insert.mp hv with rfl|hJv
    · rw [dist_comm]; exact (h u hJu).le
    exact sep u hJu v hJv ne
  have hM : (insert i J).card ≤ M :=
    Nat.le_floor (separated_card hδ hR (fun j hj => bound j (sub hj)) add)
  have he : (insert i J).card ≤ k := Nat.le_findGreatest (P := possible) hM ⟨_,rfl,sub,add⟩
  rw [Finset.card_insert_of_notMem out,hk] at he
  omega

end QINilpotent.PaperI.Geometry
