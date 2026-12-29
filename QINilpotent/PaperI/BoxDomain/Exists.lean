module

public import QINilpotent.PaperI.BoxDomain.Hull

/-! A fixed invariant compact box can contain any prescribed compact set as well as a neighbourhood and the chosen generators. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Metric

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c) [FiniteDimensional ℝ L] [FiniteDimensional ℝ V]
variable {Z ι : Type*} [AddCommGroup Z] [Module ℝ Z]
    {τ : Triple V Z} (f : Flag.Frame τ ι)
variable {H} (U : Substitution H) [IsIsometricSMul G G] [Fintype ι]

theorem box_exists {S : Set G} (hS : IsCompact S) :
    ∃ Q : Set G, Box f U Q ∧ S ⊆ Q := by
  obtain ⟨C,hC,est⟩ := U.uniform
  let T := Set.range (fun j => H.horizontal.lift (f.e j))
  obtain ⟨R,hR⟩ := (hS.union (Set.finite_range
    (fun j => H.horizontal.lift (f.e j))).isCompact).isBounded.subset_closedBall (1:G)
  have he := pieceBound_nonneg f
  let b := pieceBound f + 1
  have hp : 0 < b := by unfold b; positivity
  let a := max R 1
  have ha : 0 < a := zero_lt_one.trans_le (le_max_right _ _)
  let Q := coreBall f U (C*b*a)
  have sub : closedBall (1:G) a ⊆ Q := by
    intro w hw A h
    have hh := est A b hp (fun v => (h.norm v).trans
      (mul_le_mul_of_nonneg_right (lt_add_one _).le (norm_nonneg _))) 1 w
    rw [map_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans
      (mem_closedBall.mp hw)) (by positivity))
  have cov : S ∪ T ⊆ Q := hR.trans ((closedBall_subset_closedBall (le_max_left R 1)).trans sub)
  exact ⟨Q,⟨coreBall_compact _ _ _,mem_of_superset (closedBall_mem_nhds _ ha) sub,
    fun j => cov (Or.inr (mem_range_self j)),coreBall_stable _ _ _⟩,fun _ h => cov (Or.inl h)⟩

end QINilpotent.PaperI.Geometry
