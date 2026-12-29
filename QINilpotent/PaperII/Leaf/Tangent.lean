module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.TangentCone.Basic

/-! Almost every point of a measurable set is a point of unique
differentiability. At a density point every direction is tangent. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E}

open scoped Pointwise

theorem ae_unique_diff (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → UniqueDiffWithinAt ℝ s x := by
  apply (ae_restrict_iff' hs).mp
  filter_upwards [ae_restrict_mem hs,Besicovitch.ae_tendsto_measure_inter_div μ s] with x hx h
  refine ⟨?_,subset_closure hx⟩
  have eq : tangentConeAt ℝ s x = univ := by
    apply eq_univ_of_forall
    intro v
    rw [tangentConeAt_eq_biInter_closure]
    refine mem_iInter₂.mpr fun U hU => Metric.mem_closure_iff.mpr fun ε hε => ?_
    have t : Tendsto (fun p : ℝ × E => p.1 • p.2) (𝓝 (0 : ℝ) ×ˢ 𝓝 v) (𝓝 0) := by
      rw [← nhds_prod_eq]
      simpa using! (continuous_fst.smul continuous_snd :
        Continuous (fun p : ℝ × E => p.1 • p.2)).tendsto (0,v)
    obtain ⟨p,hp,δ,hδ,sub⟩ := Metric.eventually_prod_nhds_iff.mp
      (show ∀ᶠ z : ℝ × E in 𝓝 (0 : ℝ) ×ˢ 𝓝 v, z.1 • z.2 ∈ U from t hU)
    have b := μ.eventually_nonempty_inter_smul_of_density_one s x h (ball v (min ε δ))
      measurableSet_ball (measure_ball_pos μ v (lt_min hε hδ)).ne'
    obtain ⟨r,⟨hr,pr⟩,y,hy,hv⟩ := (((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and (hp.filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).and b).exists
    obtain ⟨_,hx',u,hu,rfl⟩ := mem_add.mp hv
    cases mem_singleton_iff.mp hx'
    obtain ⟨w,hw,rfl⟩ := mem_smul_set.mp hu
    obtain ⟨he,hd⟩ := lt_min_iff.mp (mem_ball.mp hw)
    exact ⟨w,⟨r⁻¹,mem_univ _,r • w,⟨sub pr hd,hy⟩,inv_smul_smul₀
      (show 0 < r from hr).ne' w⟩,by rwa [dist_comm]⟩
  rw [eq,Submodule.span_univ,Submodule.top_coe]
  exact dense_univ

end QINilpotent.PaperII.Leaf
