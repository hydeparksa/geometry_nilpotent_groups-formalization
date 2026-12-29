module

public import QINilpotent.PaperII.Quarter.Conclusion

/-! Pair two alternating forms by summing their products on
ordered tuples from an orthonormal basis. The harmless factorial
factor saves choosing a set of increasing tuples. -/
@[expose] public section
namespace QINilpotent.PaperII.FormSpan
open Module Filter Topology Set Metric NNReal Forms
open scoped RealInnerProductSpace InnerProduct ContDiff

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {d : ℕ}
    {α β : Form V d} {W : Submodule ℝ (Form V d)}

noncomputable def frame (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (j : Fin d → Fin (finrank ℝ V)) : Fin d → V :=
  stdOrthonormalBasis ℝ V ∘ j

noncomputable def pair (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (d : ℕ) : Form V d →ₗ[ℝ] Dual ℝ (Form V d) :=
  ∑ j : Fin d → Fin (finrank ℝ V),
    (simple (frame V j)).toLinearMap.smulRight (simple (frame V j)).toLinearMap

theorem pair_eq (α β : Form V d) : pair V d α β =
    ∑ j, α (frame V j) * β (frame V j) := by
  simp only [pair,LinearMap.sum_apply,LinearMap.smulRight_apply]
  rfl

theorem definite (h : pair V d α α = 0) : α = 0 := by
  rw [pair_eq] at h
  have t := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp h
  apply Forms.coordinates_injective (stdOrthonormalBasis ℝ V).toBasis d
  funext j
  have z := mul_self_eq_zero.mp (t j (Finset.mem_univ _))
  change α ((stdOrthonormalBasis ℝ V).toBasis ∘ j) = 0
  rw [OrthonormalBasis.coe_toBasis]
  exact z

theorem onto : Function.Surjective (pair V d) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Dual])).mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  exact fun α h => definite (by rw [h]; rfl)

theorem span (W : Submodule ℝ (Form V d))
    (h : ∀ α, (∀ β ∈ W, pair V d α β = 0) → α ∈ W) : W = ⊤ := by
  apply Submodule.dualAnnihilator_eq_bot_iff.mp
  apply bot_unique
  intro l m
  obtain ⟨α,rfl⟩ := onto l
  have t : ∀ β ∈ W, pair V d α β = 0 := fun _ b => LinearMap.congr_fun m ⟨_,b⟩
  rw [definite (t α (h α t)),map_zero]
  exact Submodule.zero_mem _

end QINilpotent.PaperII.FormSpan
