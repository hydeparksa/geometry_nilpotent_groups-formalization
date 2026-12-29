module

public import QINilpotent.PaperI.VelocityPolynomial.Diagonal

/-! Two continuity facts for the moving directions and the spatial action. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω L : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup L] [NormedSpace ℝ L] {α : L →ₗ[ℝ] Hilbert μ}
    {I : Type*} {l : Filter I} {w : I → L} {a : L} {G : Type*} [Group G]
    [TopologicalSpace G] {S : Action G (Hilbert μ)} {g : I → G} {x : Hilbert μ}

theorem row_continuity [FiniteDimensional ℝ L] (h : ∀ a, All (α a))
    (t : Tendsto w l (𝓝 a)) :
    Approaches μ l (fun i => ⇑(α (w i))) ⇑(α a) := by
  refine ⟨h a,MomentLimit.zero_iff.mpr ⟨Eventually.of_forall (fun i =>
    HasMoments.sub (h (w i)) (h a)),fun p hp ht => ?_⟩⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  have h0 := tendsto_iff_norm_sub_tendsto_zero.mp
    (((lift h ht).continuous_of_finiteDimensional.tendsto a).comp t)
  apply h0.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [Function.comp_apply]
  rw [← map_sub,lift_norm,map_sub]
  exact lp_ae p (Lp.coeFn_sub _ _)

theorem Spatial.continuous_at_one [IsProbabilityMeasure μ] (T : Spatial S)
    (strong : S.Strong) (h : All x) (t : Tendsto g l (𝓝 1)) :
    Approaches μ l (fun i => ⇑(S.T (g i) x)) ⇑x := by
  apply Approaches.of_two h (Eventually.of_forall (fun i => T.all (g i) h))
  · have hs := ((strong x).tendsto 1).comp t
    rw [S.one,tendsto_iff_norm_sub_tendsto_zero] at hs
    apply hs.congr'
    exact Eventually.of_forall fun i => (size_two _).symm.trans (lp_ae _ (Lp.coeFn_sub _ _))
  · intro p _ _
    exact ⟨size p x,Eventually.of_forall fun i => (T.size_eq (g i) x p).le⟩

end QINilpotent.PaperI.Scaling
