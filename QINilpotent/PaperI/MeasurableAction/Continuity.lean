module

public import QINilpotent.PaperI.MeasurableAction.Orbits

/-! Steinhaus' theorem applied to small balls in the inverse orbit. -/
@[expose] public section
namespace QINilpotent.PaperI.Hull
open Module Set
open Filter Topology MeasureTheory Metric
open Cuts Mark
open scoped Pointwise ENNReal RealInnerProductSpace

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem measurable_continuous (S : Action G E) (x : E)
    (h : StronglyMeasurable (fun g => S.T g x)) : Continuous (fun g => S.T g x) := by
  let f (g : G) := S.T g⁻¹ x
  have sm : StronglyMeasurable f := h.comp_measurable measurable_inv
  let ν := Measure.haar (G := G)
  have iso (g : G) (a b : E) : dist (S.T g a) (S.T g b) = dist a b := by
    rw [dist_eq_norm,← map_sub,S.norm,dist_eq_norm]
  have atone : Tendsto (fun g => S.T g x) (𝓝 1) (𝓝 x) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨D,_,cnt,dense⟩ := sm.isSeparable_range.exists_countable_dense_subset
    let B := fun y => f ⁻¹' ball y (ε/2)
    have all : (⋃ y ∈ D, B y) = univ := by
      apply eq_univ_of_forall
      intro g
      obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp
        (dense (mem_range_self g)) (ε/2) (half_pos he)
      exact mem_iUnion₂.mpr ⟨y,hy,hd⟩
    obtain ⟨y,hy⟩ : ∃ y, 0 < ν (B y) := by
      by_contra! hz
      have zero := (measure_biUnion_null_iff (μ := ν) (s := B) cnt).mpr
        (fun i _ => nonpos_iff_eq_zero.mp (hz i))
      rw [all] at zero
      exact (isOpen_univ.measure_pos ν univ_nonempty).ne' zero
    have hm : MeasurableSet (B y) :=
      (sm.dist (stronglyMeasurable_const (b := y))).measurable measurableSet_Iio
    filter_upwards [Measure.div_mem_nhds_one_of_haar_pos ν _ hm hy] with t ht
    obtain ⟨a,ha,b,hb,rfl⟩ := ht
    have h₁ : dist (S.T a⁻¹ x) y < ε/2 := ha
    have h₂ : dist (S.T b⁻¹ x) y < ε/2 := hb
    have d := iso a (S.T b⁻¹ x) (S.T a⁻¹ x)
    rw [S.apply_inv] at d
    change dist (S.T (a/b) x) x < ε
    rw [div_eq_mul_inv,S.mul,d]
    linarith [dist_triangle_right (S.T b⁻¹ x) (S.T a⁻¹ x) y]
  refine continuous_iff_continuousAt.mpr fun g => ?_
  have e : Tendsto (fun t => g⁻¹*t) (𝓝 g) (𝓝 1) := by
    have c : Continuous (fun t : G => g⁻¹ * t) := continuous_const.mul continuous_id'
    simpa only [inv_mul_cancel] using c.tendsto g
  have lim := ((S.T g).continuous.tendsto x).comp (atone.comp e)
  change Tendsto (fun t => S.T t x) (𝓝 g) (𝓝 (S.T g x))
  simpa only [Function.comp_def,← S.mul,mul_inv_cancel_left] using lim

end QINilpotent.PaperI.Hull
