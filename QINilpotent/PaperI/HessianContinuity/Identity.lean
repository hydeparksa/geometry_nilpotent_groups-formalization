module

public import QINilpotent.PaperI.HessianContinuity.Frame

/-! The inverse function theorem transfers the moment limit from a product of basis rays to the whole group. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry

universe u
variable {Ω L : Type u} {G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M] {d : ExpChart H M}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {θ : L →ₗ[ℝ] Values M (Hilbert μ)}
variable [IsTopologicalGroup H] {m : ℕ} {D : CentralFiltration d m} (Q : Split D)
    [IsProbabilityMeasure μ] {F : Cocycle μ G d} (v : F.Velocity e θ)
variable [FiniteDimensional ℝ L] (law : smoothLaw e)

include v Q law

theorem identity_limit : MomentLimit μ (𝓝 1) F.b 0 := by
  let b := finBasis ℝ L
  let A := fun j => (b.coord j).toContinuousLinearMap.smulRight (b j)
  have he : ∑ j, A j = ContinuousLinearMap.id ℝ L := by
    ext x
    rw [sum_apply]
    exact b.sum_repr x
  have good (s : Finset (Fin (finrank ℝ L))) : admissible F e (∑ j ∈ s, A j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simpa only [ContinuousLinearMap.zero_smulRight] using
        admissible_ray v (0 : L →L[ℝ] ℝ) (0 : L)
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact admissible_add Q law (admissible_ray v _ _) ih
  have hi := good Finset.univ
  rw [he] at hi
  obtain ⟨f,hf,cf,df,mf⟩ := hi
  have dd : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ L : L →L[ℝ] L) 0 :=
    cf.contDiffAt.hasStrictFDerivAt df (by simp)
  have hm : Filter.map (e.exp ∘ f) (𝓝 0) = 𝓝 1 := by
    rw [← Filter.map_map,dd.map_nhds_eq_of_equiv,hf,e.exp.map_nhds_eq,e.zero]
  rw [← hm]
  exact ⟨mf.mem,fun p hp ht => tendsto_map'_iff.mpr (mf.dist p hp ht)⟩

end QINilpotent.PaperI.Powers
