module

public import QINilpotent.PaperII.PlaneTest.Range

/-! Borel functions of the range projection give admissible weights on frames. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {J : Subgroup (V ≃ₗ[ℝ] V)} {R S B : Submodule ℝ V} {d : ℕ}
    {L : E →L[ℝ] V} {P A C : V →L[ℝ] V}
variable {f : E → V} {k : ℝ≥0} {α β : Form V d}
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {K : Set (V →L[ℝ] V)}

omit [FiniteDimensional ℝ V] [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] in
theorem frame_span (v : Fin d → V) : (frame v).toLinearMap.range = Submodule.span ℝ (range v) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨t,rfl⟩
    change frame v t ∈ _
    rw [frame_apply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self j))
  rintro _ ⟨j,rfl⟩
  exact ⟨_,frame_axis v j⟩

omit [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] in
theorem frame_continuous : Continuous (frame (E := V) (d := d)) := by
  let L : (Fin d → V) →ₗ[ℝ] Box d →L[ℝ] V := {
    toFun := frame
    map_add' := by
      intro u v
      ext w
      simp only [add_apply,frame_apply,Pi.add_apply,smul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro t v
      ext w
      simp only [smul_apply,frame_apply,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
  exact L.continuous_of_finiteDimensional

noncomputable def flag (K : Set (V →L[ℝ] V)) (S : Submodule ℝ V) : ℝ :=
  K.indicator 1 S.starProjection

theorem weight [MeasurableSpace V] [BorelSpace V] (m : MeasurableSet K) (d : ℕ) :
    Weight d (flag K) := by
  refine ⟨⟨1,fun S => (norm_indicator_le_norm_self (s := K) (1 : (V →L[ℝ] V) → ℝ) S.starProjection).trans (by simp)⟩,?_⟩
  simp_rw [flag,← frame_span]
  exact (measurable_const.indicator m).comp
    (measurable_projector.comp frame_continuous.measurable)

noncomputable def entry (f : E → V) (x : E) := (plane f x).starProjection

theorem measurable_entry [MeasurableSpace E] [BorelSpace E] [MeasurableSpace V] [BorelSpace V]
    (f : E → V) : Measurable (entry f) :=
  measurable_projector.comp (measurable_fderiv ℝ f)

end QINilpotent.PaperII.PlaneTest
