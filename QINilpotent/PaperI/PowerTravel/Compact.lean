module

public import QINilpotent.PaperI.PowerTravel.Reach

/-! Baire gives one open set of bounded word length. Translate it through each point of a compact box. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure

variable {G L ι : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {w : ι → L}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ L] {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (H : Stratified e δ i c) [Fintype ι] (v : Basis ι ℝ V)

include H in
theorem steps_compact_box {K : Set G} (hK : IsCompact K) :
    ∃ n : ℕ, K ⊆ steps e (fun j => i (v j)) ^ n := by
  let T := steps e (fun j => i (v j))
  have : LocallyCompactSpace G := e.exp.symm.isClosedEmbedding.locallyCompactSpace
  have pow (n : ℕ) : IsCompact (T^n) := by
    induction n with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ n ih => rw [pow_succ]; exact ih.mul compact_steps
  have all (x : G) : ∃ n : ℕ, x ∈ T^n := by
    change x ∈ reachable e (fun j => i (v j))
    rw [reach_top H v]
    exact Subgroup.mem_top _
  have full : ⋃ n : ℕ, T^n = (univ : Set G) :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (all x)
  obtain ⟨n,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => (pow n).isClosed) full
  have localise (x : G) : ∃ m : ℕ, x ∈ interior (T^m) := by
    obtain ⟨m,hm⟩ := all (x * y⁻¹)
    have ht : Tendsto (fun z => y * (x⁻¹ * z)) (𝓝 x) (𝓝 y) := by
      simpa only [Pi.mul_apply,inv_mul_cancel,mul_one] using!
        (continuous_const.mul (continuous_const.mul continuous_id') :
          Continuous fun z => y * (x⁻¹ * z)).tendsto x
    refine ⟨m+n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hy)] with z hz
    rw [pow_add]
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left] using! Set.mul_mem_mul hm hz
  have mono : Monotone fun n : ℕ => interior (T^n) :=
    fun _ _ h => interior_mono (Set.pow_subset_pow_right one_steps h)
  obtain ⟨k,hk⟩ := hK.elim_directed_cover _ (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr (localise x)) mono.directed_le
  exact ⟨k,hk.trans interior_subset⟩

end QINilpotent.PaperI.Powers
