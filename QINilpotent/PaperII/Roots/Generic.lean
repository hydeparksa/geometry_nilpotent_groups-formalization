module

public import QINilpotent.PaperII.Roots.Weights

/-! Generic directions separating a finite collection of weights. A small
perturbation removes one more hyperplane without meeting an earlier one. -/
@[expose] public section
namespace QINilpotent.PaperII.Roots
open Module Filter Topology Set Metric Variation Adapted MatrixGroup
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ρ : F →ₗ[ℝ] E →ₗ[ℝ] E} {μ ν : F →ₗ[ℝ] ℝ} {x y : E}

theorem generic_avoid {s : Set (F →ₗ[ℝ] ℝ)} (hs : s.Finite) :
    ∃ H, ∀ μ ∈ s, μ ≠ 0 → μ H ≠ 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ h => (notMem_empty _ h).elim⟩
  | @insert μ s _ hs ih =>
    obtain ⟨H,h⟩ := ih
    by_cases z : μ = 0 ∨ μ H ≠ 0
    · refine ⟨H,fun ν hν n => ?_⟩
      rcases mem_insert_iff.mp hν with rfl|a
      · exact z.resolve_left n
      · exact h ν a n
    push Not at z
    obtain ⟨D,d⟩ := DFunLike.ne_iff.mp z.1
    have e : ∀ᶠ t : ℝ in 𝓝 0, ∀ ν ∈ s, ν ≠ 0 → ν (H + t • D) ≠ 0 := by
      refine (eventually_all_finite hs).mpr (fun ν a => ?_)
      by_cases n : ν = 0
      · exact .of_forall fun _ u => (u n).elim
      have c : Continuous (fun t : ℝ => ν H + t * ν D) :=
        continuous_const.add (continuous_id.mul continuous_const)
      have k := (c.tendsto 0).eventually (eventually_ne_nhds (show ν H + 0 * ν D ≠ 0 by
        simpa using h ν a n))
      filter_upwards [k] with t ht
      intro _
      rwa [map_add,map_smul,smul_eq_mul]
    obtain ⟨t,a,b⟩ := ((e.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
      self_mem_nhdsWithin).exists
    refine ⟨H + t • D,fun ν hν n => ?_⟩
    rcases mem_insert_iff.mp hν with rfl|u
    · rw [map_add,map_smul,z.2,zero_add,smul_eq_mul]
      exact mul_ne_zero (show 0 < t from b).ne' d
    · exact a ν u n

theorem generic_direction {s : Set (F →ₗ[ℝ] ℝ)} (hs : s.Finite) :
    ∃ H, Set.InjOn (fun μ : F →ₗ[ℝ] ℝ => μ H) (insert 0 s) := by
  have t := hs.insert (0 : F →ₗ[ℝ] ℝ)
  obtain ⟨H,h⟩ := generic_avoid (t.image2 (· - ·) t)
  refine ⟨H,?_⟩
  intro μ u ν v e
  by_contra n
  exact h _ (Set.mem_image2_of_mem u v) (sub_ne_zero.mpr n)
    (by rw [LinearMap.sub_apply]; exact sub_eq_zero.mpr e)

end QINilpotent.PaperII.Roots
