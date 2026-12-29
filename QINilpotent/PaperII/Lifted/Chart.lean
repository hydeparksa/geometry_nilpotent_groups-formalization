module

public import QINilpotent.PaperII.Lifted.Directions

/-! Every direction can be realised. Apply the inverse function theorem
only after projection to obtain local injectivity of the lift. -/
@[expose] public section
namespace QINilpotent.PaperII.Lifted
open Module Filter Topology Set
open scoped ContDiff

variable {G L V N : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [TopologicalSpace N] {π : N → G} {T : Set N} {A B : L →L[ℝ] L}
    [FiniteDimensional ℝ L] (H : Stratified e D i c) (S : Steps e i π T)

include H S

theorem all_directions : directions H.smooth π T = ⊤ := by
  refine H.eq_top (first S H.smooth) ?_
  intro v y h
  apply (directions H.smooth π T).isClosed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope_zero.mp (ExpChart.ad_deriv_apply H.smooth (i v) y))
  apply Eventually.of_forall
  intro t
  rw [zero_add,zero_smul,e.zero,e.Ad_one]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (conjugate S H.smooth v t y h) h)

theorem identity : Realised e π T (ContinuousLinearMap.id ℝ L) := by
  let b := finBasis ℝ L
  let A := fun j => (b.coord j).toContinuousLinearMap.smulRight (b j)
  have eq : ∑ j, A j = ContinuousLinearMap.id ℝ L := by
    ext x
    rw [sum_apply]
    exact b.sum_repr x
  have h (s : Finset (Fin (finrank ℝ L))) : Realised e π T (∑ j ∈ s, A j) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact .zero
    | insert j s n ih =>
      rw [Finset.sum_insert n]
      have m : b j ∈ directions H.smooth π T := by rw [all_directions H S]; exact Submodule.mem_top
      exact Realised.add H.smooth (m (b.coord j).toContinuousLinearMap) ih
  exact eq ▸ h Finset.univ

theorem chart {n : N} (m : n ∈ T) :
    ∃ (a : L → N) (U : Set L), U ∈ 𝓝 0 ∧ Continuous a ∧ a 0 = n ∧
      (∀ z, a z ∈ T) ∧ InjOn a U := by
  obtain ⟨f,b,_,cf,df,cb,ob,mb⟩ := identity H S
  have d : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ L : L →L[ℝ] L) 0 :=
    cf.contDiffAt.hasStrictFDerivAt df (by simp)
  let a := d.toOpenPartialHomeomorph f
  refine ⟨fun z => b (z,n),a.source,a.open_source.mem_nhds d.mem_toOpenPartialHomeomorph_source,
    cb.comp (continuous_id.prodMk continuous_const),ob n m,fun z => (mb z n m).1,?_⟩
  intro z hz w hw eq
  have h := congrArg π eq
  rw [(mb z n m).2,(mb w n m).2] at h
  exact a.injOn hz hw (e.exp.injective (mul_left_cancel h))

end QINilpotent.PaperII.Lifted
