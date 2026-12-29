module

public import QINilpotent.PaperII.TraceAxes.Chart

/-! A countable measurable partition retains the same integral error bound. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneTest
open Module Filter Topology Set Metric NNReal Forms MeasureTheory Leaf
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped RealInnerProductSpace InnerProduct ContDiff
open MatrixGroup Variation Adapted Orbit
open scoped Submodule

variable {E Y : Type*} [MeasurableSpace E] [MeasurableSpace Y]
    {μ : Measure E} {f g : E → ℝ} {a : E → Y} {K : Set Y} {ε : ℝ}

theorem partition_bound (p : Integrable f μ) (q : Integrable g μ) (m : Measurable a)
    (k : MeasurableSet K) (S : ℕ → Set Y) (s : ∀ i, MeasurableSet (S i))
    (cover : ∀ᵐ x ∂μ, ∃ i, a x ∈ S i)
    (t : ∀ i, ∀ T ⊆ S i, MeasurableSet T →
      ‖∫ x in a ⁻¹' T, f x ∂μ‖ ≤ ε * ∫ x in a ⁻¹' T, g x ∂μ) :
    ‖∫ x in a ⁻¹' K, f x ∂μ‖ ≤ ε * ∫ x in a ⁻¹' K, g x ∂μ := by
  let T (i : ℕ) := K ∩ disjointed S i
  have u (i) : MeasurableSet (T i) := k.inter (MeasurableSet.disjointed s i)
  have w (i) := (u i).preimage m
  have d : Pairwise (Function.onFun Disjoint (fun i => a ⁻¹' T i)) := by
    intro i j h
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (disjoint_disjointed S h) x.2 y.2
  have e : a ⁻¹' K =ᵐ[μ] ⋃ i, a ⁻¹' T i := by
    filter_upwards [cover] with x h
    have r : a x ∈ ⋃ i, disjointed S i := by rw [iUnion_disjointed]; exact mem_iUnion.mpr h
    obtain ⟨i,b⟩ := mem_iUnion.mp r
    exact ⟨fun z => mem_iUnion.mpr ⟨i,z,b⟩,fun z => by
      obtain ⟨j,l⟩ := mem_iUnion.mp z
      exact l.1⟩
  rw [setIntegral_congr_set e,setIntegral_congr_set e]
  refine (hasSum_integral_iUnion w d p.integrableOn).norm_le_of_bounded
    ((hasSum_integral_iUnion w d q.integrableOn).mul_left ε) ?_
  exact fun i => t i (T i) (fun _ z => disjointed_subset S i z.2) (u i)

end QINilpotent.PaperII.PlaneTest
