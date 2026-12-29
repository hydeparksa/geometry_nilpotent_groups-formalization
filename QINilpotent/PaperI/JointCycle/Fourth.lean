module

public import QINilpotent.PaperI.JointGrowth.Theorem
public import QINilpotent.PaperI.SmoothOrbit.Growth

/-! The two moments needed on a cycle are read off the same dyadic estimate. The comparison with a fourth-moment increment is exact. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {S : Action G (Hilbert μ)}
    {α : L →ₗ[ℝ] Hilbert μ} (P : Spatial S) (strong : S.Strong)

variable [IsProbabilityMeasure μ] {R : FourthAction S} {β : L →ₗ[ℝ] Fourth μ}

theorem size_four (x : Fourth μ) : size 4 (embed x) = ‖x‖ := by
  rw [size,lp_ae _ (embed_ae x),Lp.norm_def,toReal_eLpNorm]

theorem Growth.fourth
    (h : Growth (fun g p => size p (Scalar.integral e S α g)))
    (ha : ∀ X, embed (β X) = α X) : Window.ThirdGrowth R e β := by
  have eq : Window.lower β = α := LinearMap.ext ha
  intro B hB
  obtain ⟨A,hA,hb⟩ := h B hB
  refine ⟨(fun j => A j 2),(fun j => A j 4),?_ ,?_,fun j => hA.nonneg j 2,
    fun j => hA.nonneg j 4,fun j g hg => ?_⟩
  · simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      hA.summable le_rfl (by simp : (2:ℝ≥0∞) ≠ ∞)
  · simpa only [ENNReal.toReal_ofNat,Real.rpow_ofNat] using
      hA.summable (by norm_num : (2:ℝ≥0∞) ≤ 4) (by norm_num)
  rw [← size_two,← size_four,Window.embed_increment,eq]
  exact ⟨hb j g hg 2 le_rfl (by simp),hb j g hg 4 (by norm_num) (by norm_num)⟩

end QINilpotent.PaperI.OneThird
