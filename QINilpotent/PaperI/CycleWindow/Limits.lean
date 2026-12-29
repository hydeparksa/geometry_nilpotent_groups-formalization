module

public import QINilpotent.PaperI.CycleWindow.Difference

/-! Uniform summability of adjacent differences. Each fixed cut recovers its own primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)}
variable {ι : Type*} {I : Finset ι} {a : ι → L} {b : ι → Fourth μ}
    {Y : L} {α : L →ₗ[ℝ] Fourth μ}
    {R : FourthAction S} {h u : Fourth μ} {dh du : L →ₗ[ℝ] Fourth μ}
variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)
    (he : Divergence I a b Y α S e)
    (W : Window R e α (directions I a Y)) {P : ℕ → Space S}
    {p : ℕ → Hilbert μ} (hp : ∀ j v, S.HasD e v (p j) ((P j).P (embed (α v))))

include he hS law
namespace Window

theorem diagonal :
    Tendsto (fun n => ⟪form I a b α,embed (W.u n)⟫) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    diag_bound hS law he (W.graph n) (by positivity : 0 < (2:ℝ)^n)
      (W.size₄ n) (W.rem₄ n) (W.size₂ n))
    (W.cost_sum _ (by positivity)).tendsto_atTop_zero

theorem adjacent_bound (M : Space S) (n : ℕ) :
    |⟪form I a b α,W.test M (n+1)⟫ - ⟪form I a b α,W.test M n⟫| ≤
      cost (∑ i ∈ I, ‖b i‖) (2^n) (W.adjacent n) (W.B n) := by
  have hh : S.Graph e (W.test M (n+1) - W.test M n) (W.deriv M (n+1) - W.deriv M n) :=
    fun v => (W.test_graph M (n+1) v).sub (W.test_graph M n v)
  rw [← inner_sub_right]
  exact cycle_bound hS law he (W.graph n) hh (by positivity) (W.test_adj M n)
    (fun _ hv => W.deriv_adj M n hv) (W.size₄ n) (W.rem₄ n)

include hp in
theorem fixed_limit (j : ℕ) :
    Tendsto (fun n => ⟪form I a b α,W.test (P j) n⟫) atTop (𝓝 ⟪form I a b α,p j⟫) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg)
    _ (W.fixed_sum (∑ i ∈ I, ‖b i‖) (by positivity) ‖p j‖ (norm_nonneg _)).tendsto_atTop_zero
  intro n
  let d := (P j).P.toLinearMap.comp (embed.toLinearMap.comp α)
  have hh : S.Graph e (W.test (P j) n - p j) (W.deriv (P j) n - d) :=
    fun v => (W.test_graph _ n v).sub (hp j v)
  rw [Real.dist_eq,← inner_sub_right]
  apply cycle_bound hS law he (W.graph n) hh (by positivity)
    (W.test_p _ n _) _ (W.size₄ n) (W.rem₄ n)
  intro v hv
  exact (W.deriv_bound (P j) n hv).trans (by
    gcongr; exact le_add_of_nonneg_right (by positivity))

end Window

end QINilpotent.PaperI.Mark
