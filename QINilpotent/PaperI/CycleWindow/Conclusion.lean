module

public import QINilpotent.PaperI.CycleWindow.Limits

/-! The scalar cycle limit under a common second and fourth moment window. -/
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

include hS law he hp W in
theorem window_cycle (hP : Common e P) :
    Tendsto (fun j => ⟪p j,form I a b α⟫) atTop (𝓝 0) := by
  simp_rw [real_inner_comm (form I a b α)]
  refine exchange (fun j n => ⟪form I a b α,W.test (P j) n⟫)
    (fun n => ⟪form I a b α,embed (W.u n)⟫) _
    (W.fixed_limit hS law he hp) ?_ (W.diagonal hS law he)
    (W.adj_sum (∑ i ∈ I, ‖b i‖) (by positivity)) (fun j => W.adjacent_bound hS law he (P j))
  exact fun n => tendsto_const_nhds.inner (𝕜 := ℝ) (hP.centred (W.centred n))

end QINilpotent.PaperI.Mark
