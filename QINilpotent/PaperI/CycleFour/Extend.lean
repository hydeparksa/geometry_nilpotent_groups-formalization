module

public import QINilpotent.PaperI.CycleFour.Average

/-! An identity on the fourth-moment graph tested against arbitrary second-moment graph vectors. -/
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
variable [FiniteDimensional ℝ L] (hS : S.Strong) (law : smoothLaw e)
    (R : FourthAction S) {ι : Type*} (I : Finset ι) (z : ι → Hilbert μ) (a : ι → L) (y : Hilbert μ)
    (test : ∀ u d, R.Graph e u d → ∑ i ∈ I, ⟪z i,embed (d (a i))⟫ = ⟪y,embed u⟫)

include hS law test

theorem on_average [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
    (φ : Test e univ) (x : Hilbert μ) :
    ∑ i ∈ I, ⟪z i,S.D e (a i) (Action.avg ν φ x S)⟫ = ⟪y,Action.avg ν φ x S⟫ := by
  let F (v : Hilbert μ) := ∑ i ∈ I, ⟪z i,S.D e (a i) (Action.avg ν φ v S)⟫
  let W (v : Hilbert μ) := ⟪y,Action.avg ν φ v S⟫
  have hf : Continuous F := continuous_finsetSum _ fun i _ =>
    continuous_const.inner (average_D_cont ν hS law φ (a i))
  have hw : Continuous W := continuous_const.inner (averageCLM ν φ hS).continuous
  refine congrFun (embed_dense.equalizer hf hw ?_) x
  funext v
  obtain ⟨d,hd⟩ := R.mollify_graph ν law φ v
  have he (b : L) : S.D e b (Action.avg ν φ (embed v) S) = embed (d b) := by
    apply HasDerivAt.unique ((Action.smooth_avg ν hS φ _ law).hasD law b)
    rw [← R.mollify_embed ν φ v]
    exact (hd b).lift
  simp only [Function.comp_apply,F,W,he,test _ _ hd,R.mollify_embed ν φ v]

open MeasureTheory.Measure

theorem extend_four {x : Hilbert μ} {d : L →ₗ[ℝ] Hilbert μ} (h : S.Graph e x d) :
    ∑ i ∈ I, ⟪z i,d (a i)⟫ = ⟪y,x⟫ := by
  let _ := e.exp.t2Space
  let _ := e.exp.locallyCompactSpace_iff.mp inferInstance
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let ν : Measure G := haar
  let F (i : ι) : C(G,ℝ) :=
    ⟨fun g => ⟪z i,S.moved e d (a i) g⟫, continuous_const.inner (hS.moved_cont (a i))⟩
  let H : C(G,ℝ) := ⟨fun g => ⟪y,S.T g x⟫, continuous_const.inner (hS x)⟩
  have he : ∑ i ∈ I, F i = H := by
    apply regular_injective ν (e := e)
    rw [_root_.map_sum]
    apply LinearMap.ext
    intro φ
    rw [LinearMap.sum_apply]
    have hk := on_average hS law R I z a y test ν φ x
    simp_rw [h.pair_avg ν hS law φ,Action.avg_inner ν hS φ] at hk
    simpa only [regular_apply,F,H,ContinuousMap.coe_mk,Complex.ofReal_sum] using
      congrArg Complex.ofReal hk
  have hh := DFunLike.congr_fun he 1
  simpa only [sum_apply,F,H,ContinuousMap.coe_mk,Action.moved,inv_one,e.Ad_one,S.one]
    using hh

end QINilpotent.PaperI.Mark
